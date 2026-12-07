import v8 from 'node:v8';
v8.setFlagsFromString('--no-liftoff');
v8.setFlagsFromString('--no-wasm-lazy-compilation');
import * as fs from 'node:fs';
import { performance } from 'node:perf_hooks';

const PROFILE = process.env.MAKEFUN_PROFILE === '1';
// Minimal zero-dependency WebAssembly binary emitter for Rubiks Cube WASM solver
// Supports i32 ops, linear memory load/store, structured control flow, imports, exports.

function uleb(v, out) {
  v >>>= 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v) b |= 0x80;
    out.push(b);
  } while (v);
}

function sleb(v, out) {
  v |= 0;
  let more = true;
  while (more) {
    let b = v & 0x7f;
    v >>= 7;
    if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) {
      more = false;
    } else {
      b |= 0x80;
    }
    out.push(b);
  }
}

function strBytes(s, out) {
  uleb(s.length, out);
  for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i));
}

function section(id, body, out) {
  if (!body.length) return;
  out.push(id);
  uleb(body.length, out);
  for (let i = 0; i < body.length; i++) out.push(body[i]);
}

const I32 = 0x7f;
const VOID = 0x40;

class CodeBuf {
  constructor() { this.b = []; }
  op(...xs) { for (let i = 0; i < xs.length; i++) this.b.push(xs[i]); return this; }
  i32c(v) { this.b.push(0x41); sleb(v, this.b); return this; }
  get(i) { this.b.push(0x20); uleb(i, this.b); return this; }
  set(i) { this.b.push(0x21); uleb(i, this.b); return this; }
  tee(i) { this.b.push(0x22); uleb(i, this.b); return this; }
  gget(i) { this.b.push(0x23); uleb(i, this.b); return this; }
  gset(i) { this.b.push(0x24); uleb(i, this.b); return this; }
  load32(off = 0) { this.b.push(0x28, 2); uleb(off, this.b); return this; }
  load8u(off = 0) { this.b.push(0x2d, 0); uleb(off, this.b); return this; }
  load16u(off = 0) { this.b.push(0x2f, 1); uleb(off, this.b); return this; }
  store32(off = 0) { this.b.push(0x36, 2); uleb(off, this.b); return this; }
  store8(off = 0) { this.b.push(0x3a, 0); uleb(off, this.b); return this; }
  store16(off = 0) { this.b.push(0x3b, 1); uleb(off, this.b); return this; }
  block(t = VOID) { this.b.push(0x02, t); return this; }
  loop(t = VOID) { this.b.push(0x03, t); return this; }
  if_(t = VOID) { this.b.push(0x04, t); return this; }
  else_() { this.b.push(0x05); return this; }
  end() { this.b.push(0x0b); return this; }
  br(d) { this.b.push(0x0c); uleb(d, this.b); return this; }
  brIf(d) { this.b.push(0x0d); uleb(d, this.b); return this; }
  ret() { this.b.push(0x0f); return this; }
  call(idx) { this.b.push(0x10); uleb(idx, this.b); return this; }
  drop() { this.b.push(0x1a); return this; }
  select() { this.b.push(0x1b); return this; }
  eqz() { this.b.push(0x45); return this; }
  eq() { this.b.push(0x46); return this; }
  ne() { this.b.push(0x47); return this; }
  lts() { this.b.push(0x48); return this; }
  ltu() { this.b.push(0x49); return this; }
  gts() { this.b.push(0x4a); return this; }
  gtu() { this.b.push(0x4b); return this; }
  les() { this.b.push(0x4c); return this; }
  leu() { this.b.push(0x4d); return this; }
  ges() { this.b.push(0x4e); return this; }
  geu() { this.b.push(0x4f); return this; }
  add() { this.b.push(0x6a); return this; }
  sub() { this.b.push(0x6b); return this; }
  mul() { this.b.push(0x6c); return this; }
  divs() { this.b.push(0x6d); return this; }
  and() { this.b.push(0x71); return this; }
  or() { this.b.push(0x72); return this; }
  xor() { this.b.push(0x73); return this; }
  shl() { this.b.push(0x74); return this; }
  shrs() { this.b.push(0x75); return this; }
  shru() { this.b.push(0x76); return this; }
}

class WasmModule {
  constructor() {
    this.types = [];
    this.imports = [];
    this.funcs = [];
    this.globals = [];
    this.exports = [];
  }
  addType(params, results) {
    const key = params.join(',') + '->' + results.join(',');
    for (let i = 0; i < this.types.length; i++) {
      if (this.types[i].key === key) return i;
    }
    const idx = this.types.length;
    this.types.push({ key, params, results });
    return idx;
  }
  importMemory(mod, name, minPages, maxPages) {
    this.imports.push({ kind: 2, mod, name, minPages, maxPages });
  }
  importFunc(mod, name, params, results) {
    const ti = this.addType(params, results);
    const funcIdx = this.imports.filter((x) => x.kind === 0).length;
    this.imports.push({ kind: 0, mod, name, ti });
    return funcIdx;
  }
  addGlobal(val = 0, mut = 1) {
    const idx = this.globals.length;
    this.globals.push({ val, mut });
    return idx;
  }
  addFunc(params, results, locals, buildFn, exportName = null) {
    const ti = this.addType(params, results);
    const numImportFuncs = this.imports.filter((x) => x.kind === 0).length;
    const funcIdx = numImportFuncs + this.funcs.length;
    this.funcs.push({ ti, params, results, locals, buildFn });
    if (exportName) this.exports.push({ name: exportName, kind: 0, idx: funcIdx });
    return funcIdx;
  }
  build() {
    const out = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
    // 1: Type section
    {
      const b = [];
      uleb(this.types.length, b);
      for (const t of this.types) {
        b.push(0x60);
        uleb(t.params.length, b);
        for (const p of t.params) b.push(p);
        uleb(t.results.length, b);
        for (const r of t.results) b.push(r);
      }
      section(1, b, out);
    }
    // 2: Import section
    if (this.imports.length) {
      const b = [];
      uleb(this.imports.length, b);
      for (const imp of this.imports) {
        strBytes(imp.mod, b);
        strBytes(imp.name, b);
        b.push(imp.kind);
        if (imp.kind === 0) {
          uleb(imp.ti, b);
        } else if (imp.kind === 2) {
          if (imp.maxPages !== undefined) {
            b.push(0x01);
            uleb(imp.minPages, b);
            uleb(imp.maxPages, b);
          } else {
            b.push(0x00);
            uleb(imp.minPages, b);
          }
        }
      }
      section(2, b, out);
    }
    // 3: Function section
    {
      const b = [];
      uleb(this.funcs.length, b);
      for (const f of this.funcs) uleb(f.ti, b);
      section(3, b, out);
    }
    // 6: Global section
    if (this.globals.length) {
      const b = [];
      uleb(this.globals.length, b);
      for (const g of this.globals) {
        b.push(I32, g.mut, 0x41);
        sleb(g.val, b);
        b.push(0x0b);
      }
      section(6, b, out);
    }
    // 7: Export section
    if (this.exports.length) {
      const b = [];
      uleb(this.exports.length, b);
      for (const e of this.exports) {
        strBytes(e.name, b);
        b.push(e.kind);
        uleb(e.idx, b);
      }
      section(7, b, out);
    }
    // 10: Code section
    {
      const b = [];
      uleb(this.funcs.length, b);
      for (const f of this.funcs) {
        const cb = new CodeBuf();
        f.buildFn(cb);
        cb.end();
        const body = [];
        if (f.locals > 0) {
          uleb(1, body);
          uleb(f.locals, body);
          body.push(I32);
        } else {
          uleb(0, body);
        }
        for (let i = 0; i < cb.b.length; i++) body.push(cb.b[i]);
        uleb(body.length, b);
        for (let i = 0; i < body.length; i++) b.push(body[i]);
      }
      section(10, b, out);
    }
    return new Uint8Array(out);
  }
}



const tStart = PROFILE ? performance.now() : 0;

// === Shared WebAssembly Linear Memory (~102 MB) ===
const WASM_PAGES = 400 + 2016; // 104 MB
const wasmMem = new WebAssembly.Memory({ initial: WASM_PAGES, maximum: WASM_PAGES });
const memBuf = wasmMem.buffer;
const memU8 = new Uint8Array(memBuf);
const memU16 = new Uint16Array(memBuf);
const memI32 = new Int32Array(memBuf);
let memPtr = 64;
function allocU8(n) { const o = memPtr; memPtr = (memPtr + n + 7) & ~7; return { off: o, arr: new Uint8Array(memBuf, o, n) }; }
function allocU16(n) { const o = memPtr; memPtr = (memPtr + n * 2 + 7) & ~7; return { off: o, arr: new Uint16Array(memBuf, o, n) }; }
function allocI32(n) { const o = memPtr; memPtr = (memPtr + n * 4 + 7) & ~7; return { off: o, arr: new Int32Array(memBuf, o, n) }; }


// === Constants & Helpers ===
const F = 'URFDLB';
const D = (s) => [...s].map((c) => c.charCodeAt(0) - 48);
const U8 = (n) => new Uint8Array(n);
const U16 = (n) => new Uint16Array(n);
const U32 = (n) => new Uint32Array(n);

const T = 2187;
const E = 2048;
const S = 495;
const FACT8 = 40320;
const FACT4 = 24;
const USS_N = S * FACT4;

const ID0 = U8(20);
const UR = D('8D=AC?F:A8E9C;G:@DFB');
const M = [];
const _sm = allocI32(4096); const sm = new Uint32Array(memBuf, _sm.off, 4096);

const POP8 = U8(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);

function ml(a, b, c = U8(20)) {
  for (let i = 0; i < 8; i++) {
    const x = b[i];
    const v = a[x & 7] + (x & 24);
    c[i] = v >= 24 ? v - 24 : v;
  }
  for (let i = 8; i < 20; i++) {
    const x = b[i];
    c[i] = a[(x & 15) + 8] ^ (x & 16);
  }
  return c;
}

function mlLeft(mCube, a, c) {
  for (let i = 0; i < 8; i++) {
    const x = a[i];
    const v = mCube[x & 7] + (x & 24);
    c[i] = v >= 24 ? v - 24 : v;
  }
  for (let i = 8; i < 20; i++) {
    const x = a[i];
    c[i] = mCube[(x & 15) + 8] ^ (x & 16);
  }
}

function mlEdges(a, b, c) {
  for (let i = 8; i < 20; i++) {
    const x = b[i];
    c[i] = a[(x & 15) + 8] ^ (x & 16);
  }
}

function iv(a) {
  const w = U8(20);
  for (let i = 0; i < 8; i++) {
    const r = a[i];
    const o = r >> 3;
    w[r & 7] = (o ? (3 - o) << 3 : 0) + i;
  }
  for (let i = 8; i < 20; i++) {
    const r = a[i];
    w[8 + (r & 15)] = (i - 8) | (r & 16);
  }
  return w;
}

function gT(a) {
  return (
    (((((a[0] >> 3) * 3 + (a[1] >> 3)) * 3 + (a[2] >> 3)) * 3 + (a[3] >> 3)) * 3 + (a[4] >> 3)) * 9 +
    (a[5] >> 3) * 3 +
    (a[6] >> 3)
  );
}

function gF(a) {
  let r = 0;
  for (let i = 8; i < 19; i++) r = (r << 1) | (a[i] >> 4);
  return r;
}

function gS(a) {
  let r = 0;
  for (let i = 8; i < 20; i++) r = (r << 1) | ((a[i] & 15) > 7 ? 1 : 0);
  return sm[r];
}

function perm8ToIdx(arr, off) {
  let v = arr[off] & 7;
  let idx = v;
  let seen = 1 << v;
  v = arr[off + 1] & 7;
  idx = idx * 7 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 2] & 7;
  idx = idx * 6 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 3] & 7;
  idx = idx * 5 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 4] & 7;
  idx = idx * 4 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 5] & 7;
  idx = idx * 3 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 6] & 7;
  idx = idx * 2 + (v - POP8[seen & ((1 << v) - 1)]);
  return idx;
}

function perm4ToIdx(arr, off) {
  let v = arr[off] & 3;
  let idx = v;
  let seen = 1 << v;
  v = arr[off + 1] & 3;
  idx = idx * 3 + (v - POP8[seen & ((1 << v) - 1)]);
  seen |= 1 << v;
  v = arr[off + 2] & 3;
  idx = idx * 2 + (v - POP8[seen & ((1 << v) - 1)]);
  return idx;
}

const slBuf = U8(4);
function gUSS(a) {
  let r = 0;
  let k = 0;
  for (let i = 8; i < 20; i++) {
    const e = a[i] & 15;
    if (e > 7) {
      r = (r << 1) | 1;
      slBuf[k++] = e - 8;
    } else {
      r <<= 1;
    }
  }
  return sm[r] * FACT4 + perm4ToIdx(slBuf, 0);
}

const sU = (s, t) => ((s ^ t) & 9) | ((((t > 7 ? -(s >> 1) : s >> 1) + (s & 1 ? -(t >> 1) : t >> 1)) & 3) << 1);
const si = (s) => ((s & 9) % 9 ? s : s ^ ((s & 2) << 1));
const _sUTab = allocU8(256); const sUTab = _sUTab.arr;
for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) sUTab[(a << 4) | b] = sU(a, b);

const sM = U8(16 * 18);
const _tC = allocU16(T * 16); const tC = _tC.arr;
const _tM = allocU16(T * 18); const tM = _tM.arr;
const _R2 = allocI32(S * E); const R2 = new Uint32Array(memBuf, _R2.off, S * E);
const nC = 64430;
const _fS = allocI32(nC * 18); const fS = new Uint32Array(memBuf, _fS.off, nC * 18);
const _P = allocU8((nC * T + 1) >> 1); const P = _P.arr;
const _clMinPr = allocU8(nC); const clMinPr = _clMinPr.arr;
clMinPr.fill(9);
clMinPr[0] = 0;
let CL1 = 0, TW1 = 0;
const _B8 = allocU8((nC * T + 7) >> 3); const B8 = _B8.arr;
const _sY = allocU16(nC); const sY = _sY.arr;
const _bfsQ0 = allocI32(3_200_000);
const _bfsQ1 = allocI32(3_200_000);
const gp = (x) => (P[x >> 1] >> ((x & 1) << 2)) & 15;

const AX = [2, 0, 1, 5, 3, 4];
let U2;

// === Phase-1 Sym16 Table Init (Exact 8-ply, 70.45 MB 4-bit + 17.6 MB B8) ===
{
  const g0 = U8(20);
  const g1 = U8(20);
  const g2 = U8(20);
  for (let i = 0; i < 20; i++) {
    ID0[i] = i < 8 ? i : i - 8;
    g0[i] = i < 8 ? i ^ 1 : i > 15 ? (i - 8) ^ 1 : ((i - 8) & 4) | ((14 - i) & 3);
    g1[i] = i < 8 ? (i & 4) | ((i + 3) & 3) : (((i - 8) & 12) | ((i - 5) & 3)) | (i > 15 ? 16 : 0);
    g2[i] = g0[i] ^ (i < 16 ? 4 : 0);
  }
  U2 = ml(UR, UR);
  for (let i = 0; i < 2; i++) {
    let a = ID0.slice();
    for (let j = 0; j < 4; j++) a[i * 4 + j] = a[8 + i * 4 + j] = i * 4 + ((j + (i ? 1 : 3)) % 4);
    for (let k = 0; k < 3; k++) {
      const b = ml(a, a);
      M.push(a, b, ml(b, a));
      a = ml(U2, ml(a, UR));
    }
  }
  for (let r = 0, n = 0; n < 4096; n++) {
    let k = 0;
    for (let u = n; u; u &= u - 1) k++;
    if (k === 4) sm[n] = r++;
  }

  const SY = [];
  for (let s = 0; s < 16; s++) {
    let a = ID0;
    if (s & 1) a = ml(a, g0);
    for (let k = 0; k < ((s >> 1) & 3); k++) a = ml(a, g1);
    if (s > 7) a = ml(a, g2);
    SY.push(a);
  }

  const cj = globalThis._cj = (c, s) => {
    const x = ml(SY[si(s)], ml(c, SY[s]));
    if (s & 1) {
      for (let j = 0; j < 8; j++) x[j] = (x[j] & 7) + (((3 - (x[j] >> 3)) % 3) << 3);
    }
    return x;
  };

  const MS = M.map((x) => x.join(','));
  for (let s = 0; s < 16; s++) {
    for (let m = 0; m < 18; m++) {
      sM[s * 18 + m] = MS.indexOf(cj(M[m], s).join(','));
    }
  }

  const fC = U16(E * 16);
  const sJ = U16(S * 16);
  const sK = U16(S * 16);
  const fM = U16(E * 18);
  const lM = U16(S * 18);

  const bfsCoord = (N, fn, mv, cb) => {
    const q = [ID0];
    const vis = U8(N);
    vis[0] = 1;
    for (let i = 0; i < q.length; i++) {
      const c = q[i];
      const x = fn(c);
      if (cb) cb(x, c);
      for (let m = 0; m < 18; m++) {
        const z = ml(c, M[m]);
        const y = fn(z);
        mv[x * 18 + m] = y;
        if (!vis[y]) {
          vis[y] = 1;
          q.push(z);
        }
      }
    }
  };

  bfsCoord(T, gT, tM, (n, c) => {
    for (let s = 0; s < 16; s++) tC[n * 16 + s] = gT(cj(c, s));
  });
  bfsCoord(E, gF, fM, (n, c) => {
    const d = U8(20);
    for (let i = 0; i < 20; i++) d[i] = i < 8 ? c[i] : (i - 8) | (c[i] & 16);
    for (let s = 0; s < 16; s++) fC[n * 16 + s] = gF(cj(d, s));
  });
  bfsCoord(S, gS, lM, (n, c) => {
    const d = U8(20);
    for (let i = 0; i < 20; i++) d[i] = i < 8 ? c[i] : c[i] & 15;
    for (let s = 0; s < 16; s++) {
      const z = cj(d, s);
      sJ[n * 16 + s] = gS(z);
      sK[n * 16 + s] = gF(z);
    }
  });

  const rS = U16(nC);
  const rF = U16(nC);
  // sY allocated in wasmMem
  let cnt = 0;
  for (let i = 0; i < S; i++) {
    for (let j = 0; j < E; j++) {
      const r = i * E + j;
      if (R2[r]) continue;
      const u = cnt++;
      rS[u] = i;
      rF[u] = j;
      let k = 0;
      for (let s = 0; s < 16; s++) {
        const t = sJ[i * 16 + s] * E + (fC[j * 16 + s] ^ sK[i * 16 + s]);
        if (t === r) k |= 1 << s;
        if (!R2[t]) R2[t] = ((u + 1) << 4) | si(s);
      }
      sY[u] = k;
    }
  }
  for (let i = 0; i < nC; i++) {
    for (let m = 0; m < 18; m++) {
      fS[i * 18 + m] = R2[lM[rS[i] * 18 + m] * E + fM[rF[i] * 18 + m]] - 16;
    }
  }

  P.fill(0x99);
  P[0] = 0x90;
  B8[0] = 1;
  // Run P1 BFS (d=1..7) + d=8 linear scan + sequential B8 pack in WASM (~210ms vs 435ms JS!)
  
  const bm = new WasmModule();
  bm.importMemory('e', 'm', WASM_PAGES, WASM_PAGES);
  const bP = _P.off, bB8 = _B8.off, bFS = _fS.off, bTM = _tM.off, bTC = _tC.off;
  const bSY = _sY.off, bCLM = _clMinPr.off, bQ0 = _bfsQ0.off, bQ1 = _bfsQ1.off;
  // buildP1() -> i32 (packs (CL1 << 16) | TW1)
  bm.addFunc([], [I32], 22, (c) => {
    // locals: 0=d, 1=nd, 2=xorVal, 3=ql, 4=nl, 5=i, 6=u, 7=cl, 8=tw, 9=oF, 10=oT, 11=m, 12=r, 13=c2, 14=t2, 15=x0, 16=symMask, 17=s, 18=xs, 19=q0Off, 20=q1Off, 21=res1
    c.i32c(bQ0).set(19);
    c.i32c(bQ1).set(20);
    c.i32c(0).i32c(0).store32(bQ0);
    c.i32c(1).set(3); // ql = 1
    c.i32c(0).set(0); // d = 0..6
    c.i32c(0).set(21);
    c.block();
    c.loop();
      c.get(0).i32c(7).geu().brIf(1);
      c.get(0).i32c(1).add().set(1); // nd = d + 1
      c.i32c(9).get(1).xor().set(2); // xorVal = 9 ^ nd
      c.i32c(0).set(4); // nl = 0
      c.i32c(0).set(5); // i = 0..ql-1
      c.block();
      c.loop();
        c.get(5).get(3).geu().brIf(1);
        c.get(19).get(5).i32c(2).shl().add().load32(0).tee(6); // u
        c.i32c(T).divs().tee(7); // cl
        c.i32c(T).mul().set(8);
        c.get(6).get(8).sub().set(8); // tw = u - cl*T
        c.get(7).i32c(18).mul().set(9);  // oF
        c.get(8).i32c(18).mul().set(10); // oT
        c.i32c(0).set(11); // m = 0..17
        c.block();
        c.loop();
          c.get(11).i32c(18).geu().brIf(1);
          c.get(9).get(11).add().i32c(2).shl().load32(bFS).tee(12); // r
          c.i32c(4).shru().set(13); // c2
          c.get(10).get(11).add().i32c(1).shl().load16u(bTM).i32c(4).shl().get(12).i32c(15).and().add().i32c(1).shl().load16u(bTC).set(14); // t2
          c.get(13).i32c(T).mul().get(14).add().set(15); // x0
          // if (P[x0] === 9)
          c.get(15).i32c(1).shru().load8u(bP).get(15).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(9).eq().if_();
            c.get(15).i32c(1).shru().tee(18);
            c.get(18).load8u(bP).get(2).get(15).i32c(1).and().i32c(2).shl().shl().xor();
            c.store8(bP);
            // clMinPr[c2] = min(clMinPr[c2], nd)
            c.get(13).load8u(bCLM).get(1).gtu().if_();
              c.get(13).get(1).store8(bCLM);
            c.end();
            c.get(1).i32c(1).eq().if_();
              c.get(13).i32c(16).shl().get(14).or().set(21);
            c.end();
            c.get(1).i32c(7).ltu().if_();
              c.get(20).get(4).i32c(2).shl().add().get(15).store32(0);
              c.get(4).i32c(1).add().set(4);
            c.end();
            // symMask = sY[c2]
            c.get(13).i32c(1).shl().load16u(bSY).tee(16);
            c.i32c(1).gtu().if_();
              c.i32c(1).set(17);
              c.block();
              c.loop();
                c.get(17).i32c(16).geu().brIf(1);
                c.get(16).i32c(1).get(17).shl().and().if_();
                  c.get(13).i32c(T).mul().get(14).i32c(4).shl().get(17).add().i32c(1).shl().load16u(bTC).add().set(18); // xs
                  c.get(18).i32c(1).shru().load8u(bP).get(18).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(9).eq().if_();
                    c.get(18).i32c(1).shru();
                    c.get(18).i32c(1).shru().load8u(bP).get(2).get(18).i32c(1).and().i32c(2).shl().shl().xor();
                    c.store8(bP);
                    c.get(1).i32c(7).ltu().if_();
                      c.get(20).get(4).i32c(2).shl().add().get(18).store32(0);
                      c.get(4).i32c(1).add().set(4);
                    c.end();
                  c.end();
                c.end();
                c.get(17).i32c(1).add().set(17);
                c.br(0);
              c.end();
              c.end();
            c.end();
          c.end();
          c.get(11).i32c(1).add().set(11);
          c.br(0);
        c.end();
        c.end();
        c.get(5).i32c(1).add().set(5);
        c.br(0);
      c.end();
      c.end();
      // swap q0Off, q1Off; ql = nl
      c.get(19).set(18); c.get(20).set(19); c.get(18).set(20);
      c.get(4).set(3);
      c.get(0).i32c(1).add().set(0);
      c.br(0);
    c.end();
    c.end();

    // Depth 8 scan (nested cl/tw, zero division, NO random B8 writes!)
    // xor8 = 9 ^ 8 = 1
    c.i32c(0).set(7); // cl = 0..nC-1
    c.i32c(0).set(6); // u = cl*T + tw
    c.block();
    c.loop();
      c.get(7).i32c(nC).geu().brIf(1);
      c.get(7).i32c(18).mul().set(9); // oF
      c.i32c(0).set(8); // tw = 0..T-1
      c.block();
      c.loop();
        c.get(8).i32c(T).geu().brIf(1);
        c.get(6).i32c(1).shru().load8u(bP).get(6).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(7).eq().if_();
          c.get(8).i32c(18).mul().set(10); // oT
          c.i32c(0).set(11);
          c.block();
          c.loop();
            c.get(11).i32c(18).geu().brIf(1);
            c.get(9).get(11).add().i32c(2).shl().load32(bFS).tee(12);
            c.i32c(4).shru().set(13);
            c.get(10).get(11).add().i32c(1).shl().load16u(bTM).i32c(4).shl().get(12).i32c(15).and().add().i32c(1).shl().load16u(bTC).set(14);
            c.get(13).i32c(T).mul().get(14).add().set(15);
            c.get(15).i32c(1).shru().load8u(bP).get(15).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(9).eq().if_();
              c.get(15).i32c(1).shru().tee(18);
              c.get(18).load8u(bP).i32c(1).get(15).i32c(1).and().i32c(2).shl().shl().xor();
              c.store8(bP);
              c.get(13).i32c(1).shl().load16u(bSY).tee(16);
              c.i32c(1).gtu().if_();
                c.i32c(1).set(17);
                c.block();
                c.loop();
                  c.get(17).i32c(16).geu().brIf(1);
                  c.get(16).i32c(1).get(17).shl().and().if_();
                    c.get(13).i32c(T).mul().get(14).i32c(4).shl().get(17).add().i32c(1).shl().load16u(bTC).add().set(18);
                    c.get(18).i32c(1).shru().load8u(bP).get(18).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(9).eq().if_();
                      c.get(18).i32c(1).shru();
                      c.get(18).i32c(1).shru().load8u(bP).i32c(1).get(18).i32c(1).and().i32c(2).shl().shl().xor();
                      c.store8(bP);
                    c.end();
                  c.end();
                  c.get(17).i32c(1).add().set(17);
                  c.br(0);
                c.end();
                c.end();
              c.end();
            c.end();
            c.get(11).i32c(1).add().set(11);
            c.br(0);
          c.end();
          c.end();
        c.end();
        c.get(8).i32c(1).add().set(8);
        c.get(6).i32c(1).add().set(6);
        c.br(0);
      c.end();
      c.end();
      c.get(7).i32c(1).add().set(7);
      c.br(0);
    c.end();
    c.end();

    // Sequential linear pack of B8 from P (4 bytes of P -> 1 byte of B8, ~12ms!)
    c.i32c(0).set(5); // bi = 0 .. ((nC*T)>>3)-1
    c.i32c((nC * T + 7) >> 3).set(3);
    c.block();
    c.loop();
      c.get(5).get(3).geu().brIf(1);
      c.get(5).i32c(2).shl().set(6); // pIdx = bi * 4
      c.i32c(0).set(4); // mask = 0
      // 4 bytes = 8 nibbles
      for (let k = 0; k < 4; k++) {
        c.get(6).i32c(k).add().load8u(bP).tee(12);
        c.i32c(15).and().i32c(9).ltu().if_(); c.get(4).i32c(1 << (k * 2)).or().set(4); c.end();
        c.get(12).i32c(4).shru().i32c(9).ltu().if_(); c.get(4).i32c(1 << (k * 2 + 1)).or().set(4); c.end();
      }
      c.get(5).get(4).store8(bB8);
      c.get(5).i32c(1).add().set(5);
      c.br(0);
    c.end();
    c.end();

    c.get(21);
  }, 'buildP1');
  const bInst = new WebAssembly.Instance(new WebAssembly.Module(bm.build()), { e: { m: wasmMem } });
  const r1 = bInst.exports.buildP1();
  CL1 = r1 >>> 16;
  TW1 = r1 & 0xffff;
}

const _rm1Face = allocU8(16); const rm1Face = _rm1Face.arr;
const _rm1MoveA = allocU8(16); const rm1MoveA = _rm1MoveA.arr;
const _rm1MoveB = allocU8(16); const rm1MoveB = _rm1MoveB.arr;
{
  const oF1 = CL1 * 18;
  const oT1 = TW1 * 18;
  for (let sy = 0; sy < 16; sy++) {
    const oS = sy * 18;
    const ms = [];
    for (let m = 0; m < 18; m++) {
      const mc = sM[oS + m];
      if (tM[oT1 + mc] === 0 && fS[oF1 + mc] < 16) ms.push(m);
    }
    rm1MoveA[sy] = ms[0];
    rm1MoveB[sy] = ms[1];
    rm1Face[sy] = (ms[0] / 3) | 0;
  }
}
const tP1 = PROFILE ? performance.now() : 0;

// === Phase-2 Move Tables, G0 cpMove18/ussMove18, & Exact Pruning Tables ===
const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const P2_FACE = P2_MOVES.map((m) => (m / 3) | 0);
const _cpMove18 = allocU16(FACT8 * 18); const cpMove18 = _cpMove18.arr;
const _ussMove18 = allocU16(USS_N * 18); const ussMove18 = _ussMove18.arr;
const _cpMove = allocU16(FACT8 * 10); const cpMove = _cpMove.arr;
const _epMove = allocU16(FACT8 * 10); const epMove = _epMove.arr;
const _spMove = allocU8(FACT4 * 10); const spMove = _spMove.arr;
const _cpSpPrun = allocU8(FACT8 * FACT4); const cpSpPrun = _cpSpPrun.arr;
const _epSpPrun = allocU8(FACT8 * FACT4); const epSpPrun = _epSpPrun.arr;

function idxToPerm8(idx, out) {
  const used = U8(8);
  let div = 5040;
  for (let i = 0; i < 8; i++) {
    const q = (idx / div) | 0;
    idx -= q * div;
    if (i < 7) div = (div / (7 - i)) | 0;
    let cnt = 0;
    for (let v = 0; v < 8; v++) {
      if (!used[v]) {
        if (cnt === q) {
          out[i] = v;
          used[v] = 1;
          break;
        }
        cnt++;
      }
    }
  }
}

function idxToPerm4(idx, out) {
  const used = U8(4);
  let div = 6;
  for (let i = 0; i < 4; i++) {
    const q = (idx / div) | 0;
    idx -= q * div;
    if (i < 3) div = (div / (3 - i)) | 0;
    let cnt = 0;
    for (let v = 0; v < 4; v++) {
      if (!used[v]) {
        if (cnt === q) {
          out[i] = v;
          used[v] = 1;
          break;
        }
        cnt++;
      }
    }
  }
}

{
  const p8 = U8(8);
  const dst8 = U8(8);
  for (let idx = 0; idx < FACT8; idx++) {
    idxToPerm8(idx, p8);
    const b18 = idx * 18;
    for (let m = 0; m < 18; m++) {
      const mv = M[m];
      for (let i = 0; i < 8; i++) dst8[i] = p8[mv[i] & 7];
      cpMove18[b18 + m] = perm8ToIdx(dst8, 0);
    }
    const b10 = idx * 10;
    for (let k = 0; k < 10; k++) {
      cpMove[b10 + k] = cpMove18[b18 + P2_MOVES[k]];
      const mv = M[P2_MOVES[k]];
      for (let i = 0; i < 8; i++) dst8[i] = p8[mv[8 + i] & 7];
      epMove[b10 + k] = perm8ToIdx(dst8, 0);
    }
  }

  const p4 = U8(4);
  const dst4 = U8(4);
  for (let idx = 0; idx < FACT4; idx++) {
    idxToPerm4(idx, p4);
    const base = idx * 10;
    for (let k = 0; k < 10; k++) {
      const mv = M[P2_MOVES[k]];
      for (let i = 0; i < 4; i++) dst4[i] = p4[(mv[16 + i] & 15) - 8];
      spMove[base + k] = perm4ToIdx(dst4, 0);
    }
  }

  {
    const q = [ID0];
    const vis = U8(USS_N);
    vis[0] = 1;
    for (let i = 0; i < q.length; i++) {
      const c = q[i];
      const x = gUSS(c);
      const b18 = x * 18;
      for (let m = 0; m < 18; m++) {
        const z = ml(c, M[m]);
        const y = gUSS(z);
        ussMove18[b18 + m] = y;
        if (!vis[y]) {
          vis[y] = 1;
          q.push(z);
        }
      }
    }
  }

  const buildP2Prun = (permMove, prun) => {
    prun.fill(255);
    const q = U32(FACT8 * FACT4);
    let hd = 0;
    let tl = 0;
    prun[0] = 0;
    q[tl++] = 0;
    while (hd < tl) {
      const u = q[hd++];
      const d = prun[u] + 1;
      const p = (u / FACT4) | 0;
      const s = u - p * FACT4;
      const oP = p * 10;
      const oS = s * 10;
      for (let k = 0; k < 10; k++) {
        const v = permMove[oP + k] * FACT4 + spMove[oS + k];
        if (prun[v] === 255) {
          prun[v] = d;
          q[tl++] = v;
        }
      }
    }
  };
  buildP2Prun(cpMove, cpSpPrun);
  buildP2Prun(epMove, epSpPrun);
}

const tP2 = PROFILE ? performance.now() : 0;

// === 3MB Sym16 Corner Pruning Table hCorner (exact 0..9, 10 = >=10) ===
const tHc0 = PROFILE ? performance.now() : 0;
const _cpR = allocI32(FACT8); const cpR = _cpR.arr;
cpR.fill(-1);
let nCpC = 0;
const _HC = allocU8((2768 * T + 1) >> 1); const HC = _HC.arr;
const _cpSymMask = allocU16(2800); const cpSymMask = _cpSymMask.arr;
const _cpCM = allocI32(2800 * 18); const cpCM = _cpCM.arr;
{
  const cpRep = new Int32Array(2800);
  const c = U8(20);
  c.set(ID0);
  for (let cp = 0; cp < FACT8; cp++) {
    if (cpR[cp] >= 0) continue;
    const cls = nCpC++;
    cpRep[cls] = cp;
    idxToPerm8(cp, c);
    let mask = 0;
    for (let s = 0; s < 16; s++) {
      const z = globalThis._cj(c, si(s));
      const cp2 = perm8ToIdx(z, 0);
      if (cp2 === cp) mask |= 1 << s;
      if (cpR[cp2] < 0) cpR[cp2] = (cls << 4) | s;
    }
    cpSymMask[cls] = mask;
  }
  for (let cls = 0; cls < nCpC; cls++) {
    const rep = cpRep[cls];
    const base = cls * 18;
    const b18 = rep * 18;
    for (let m = 0; m < 18; m++) cpCM[base + m] = cpR[cpMove18[b18 + m]];
  }
  HC.fill(0xaa); // 10 = >=10
  HC[0] = 0xa0;  // 0 -> 0

  // Run HC 0..9 BFS in WASM reusing _bfsQ0/_bfsQ1 (~45ms vs ~210ms JS, -25.6MB JS heap!)
  const hm = new WasmModule();
  hm.importMemory('e', 'm', WASM_PAGES, WASM_PAGES);
  const hHC = _HC.off, hCM = _cpCM.off, hTM = _tM.off, hTC = _tC.off, hSY = _cpSymMask.off;
  const hQ0 = _bfsQ0.off, hQ1 = _bfsQ1.off;
  hm.addFunc([], [], 21, (c) => {
    // locals: 0=d, 1=nd, 2=xorVal, 3=ql, 4=nl, 5=i, 6=u, 7=cl, 8=tw, 9=oC, 10=oT, 11=m, 12=r, 13=c2, 14=t2, 15=x0, 16=smask, 17=s, 18=xs, 19=q0p, 20=q1p
    c.i32c(hQ0).set(19);
    c.i32c(hQ1).set(20);
    c.get(19).i32c(0).store32(0);
    c.i32c(1).set(3); // ql = 1
    c.i32c(0).set(0); // d = 0..8
    c.block();
    c.loop();
      c.get(0).i32c(9).geu().brIf(1);
      c.get(0).i32c(1).add().tee(1); // nd = 1..9
      c.i32c(10).xor().set(2); // xorVal = 10 ^ nd
      c.i32c(0).set(4); // nl = 0
      c.i32c(0).set(5); // i = 0
      c.block();
      c.loop();
        c.get(5).get(3).geu().brIf(1);
        c.get(19).get(5).i32c(2).shl().add().load32(0).tee(6);
        c.i32c(T).divs().tee(7); // cl
        c.i32c(T).mul().set(12);
        c.get(6).get(12).sub().set(8); // tw
        c.get(7).i32c(18).mul().set(9); // oC
        c.get(8).i32c(18).mul().set(10); // oT
        c.i32c(0).set(11); // m = 0..17
        c.block();
        c.loop();
          c.get(11).i32c(18).geu().brIf(1);
          c.get(9).get(11).add().i32c(2).shl().load32(hCM).tee(12); // r
          c.i32c(4).shru().set(13); // c2
          c.get(10).get(11).add().i32c(1).shl().load16u(hTM).i32c(4).shl().get(12).i32c(15).and().add().i32c(1).shl().load16u(hTC).set(14); // t2
          c.get(13).i32c(T).mul().get(14).add().set(15); // x0
          c.get(15).i32c(1).shru().load8u(hHC).get(15).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(10).eq().if_();
            c.get(15).i32c(1).shru().tee(12);
            c.get(12).load8u(hHC).get(2).get(15).i32c(1).and().i32c(2).shl().shl().xor().store8(hHC);
            c.get(1).i32c(9).ltu().if_();
              c.get(20).get(4).i32c(2).shl().add().get(15).store32(0);
              c.get(4).i32c(1).add().set(4);
            c.end();
            c.get(13).i32c(1).shl().load16u(hSY).tee(16);
            c.i32c(1).gtu().if_();
              c.i32c(1).set(17);
              c.block();
              c.loop();
                c.get(17).i32c(16).geu().brIf(1);
                c.get(16).i32c(1).get(17).shl().and().if_();
                  c.get(13).i32c(T).mul().get(14).i32c(4).shl().get(17).add().i32c(1).shl().load16u(hTC).add().set(18);
                  c.get(18).i32c(1).shru().load8u(hHC).get(18).i32c(1).and().i32c(2).shl().shru().i32c(15).and().i32c(10).eq().if_();
                    c.get(18).i32c(1).shru().tee(12);
                    c.get(12).load8u(hHC).get(2).get(18).i32c(1).and().i32c(2).shl().shl().xor().store8(hHC);
                    c.get(1).i32c(9).ltu().if_();
                      c.get(20).get(4).i32c(2).shl().add().get(18).store32(0);
                      c.get(4).i32c(1).add().set(4);
                    c.end();
                  c.end();
                c.end();
                c.get(17).i32c(1).add().set(17); c.br(0);
              c.end(); c.end();
            c.end();
          c.end();
          c.get(11).i32c(1).add().set(11); c.br(0);
        c.end(); c.end();
        c.get(5).i32c(1).add().set(5); c.br(0);
      c.end(); c.end();
      // swap q0p, q1p
      c.get(19).set(6); c.get(20).set(19); c.get(6).set(20);
      c.get(4).set(3);
      c.get(3).eqz().brIf(1);
      c.get(0).i32c(1).add().set(0); c.br(0);
    c.end(); c.end();
  }, 'buildHC');
  const hInst = new WebAssembly.Instance(new WebAssembly.Module(hm.build()), { e: { m: wasmMem } });
  hInst.exports.buildHC();
}
const tHc1 = PROFILE ? performance.now() : 0;


// === PRE[0..4] + Input Parsing ===
const MAX_PL = 4;
const PRE_MV = [[[]]];
const PRE_C = [[ID0]];
for (let d = 1; d <= 3; d++) {
  const mvs = [];
  const cs = [];
  const prevMv = PRE_MV[d - 1];
  const prevC = PRE_C[d - 1];
  for (let i = 0; i < prevMv.length; i++) {
    const mv = prevMv[i];
    const c = prevC[i];
    const lf = d > 1 ? (mv[d - 2] / 3) | 0 : 6;
    for (let m = 0; m < 18; m++) {
      const g = (m / 3) | 0;
      if (d === 1) {
        if (g % 3 === 0 || m % 3 === 1) continue;
      } else if (g === lf || g === lf - 3) {
        continue;
      }
      mvs.push([...mv, m]);
      cs.push(ml(c, M[m]));
    }
  }
  PRE_MV.push(mvs);
  PRE_C.push(cs);
}

const env = process.env;
const ID = env.MAKEFUN_INPUT_DIR || '/input';
const OD = env.MAKEFUN_OUTPUT_DIR || '/output';

const cubes = [];
{
  const CF = D('89D6BV0T_2];MJ?K\\HQeZSAc5:7C3U1^P@LIN[RdG<EYbW`>');
  const O = (i) => (i < 8 ? i * 3 : 8 + i * 2);
  const mk = (s, i) => {
    let m = 0;
    for (let k = O(i); k < O(i + 1); k++) m |= 1 << (s ? F.indexOf(s[CF[k]]) : (CF[k] / 9) | 0);
    return m;
  };
  const solvedMasks = [];
  for (let i = 0; i < 20; i++) solvedMasks.push(mk(null, i));

  for (const id of fs.readdirSync(ID).sort()) {
    const s = fs.readFileSync(ID + '/' + id + '/cube.txt', 'utf8').trim();
    let c = U8(20);
    for (let i = 0; i < 20; i++) {
      const t = mk(s, i);
      let p = 0;
      while (solvedMasks[p] !== t) p++;
      let o = 0;
      while (s[CF[O(i) + o]] !== F[(CF[O(p)] / 9) | 0]) o++;
      c[i] = i < 8 ? p + (o << 3) : (p - 8) | (o << 4);
    }
    const views = [];
    for (let ax = 0; ax < 3; ax++) {
      const w = iv(c);
      views.push({ ax, isInv: 0, cc: c });
      views.push({ ax, isInv: 1, cc: w });
      c = ml(U2, ml(c, UR));
    }
    let minP = 99;
    for (let vi = 0; vi < 6; vi++) {
      const cc = views[vi].cc;
      const r0 = R2[gS(cc) * E + gF(cc)] - 16;
      const cl = r0 >>> 4, sy = r0 & 15, tw = tC[gT(cc) * 16 + sy];
      const pr = gp(cl * T + tw);
      if (pr < minP) minP = pr;
    }
    const rHc = cpR[perm8ToIdx(views[0].cc, 0)];
    const hx0 = (rHc >>> 4) * T + tC[gT(views[0].cc) * 16 + (rHc & 15)];
    const hc0 = (HC[hx0 >> 1] >> ((hx0 & 1) << 2)) & 15;
    cubes.push({
      id,
      views,
      hc0,
      minP,
      cursor6: 0,
      bestLen: 99,
      bestMoves: null,
      qCache: new Array(MAX_PL + 1),
      cursor: Array.from({ length: MAX_PL + 1 }, () => [0, 0]),
      q5Cache: null,
      cursor5: [0, 0],
      q0Exp: null,
      cursor0Exp: [12, 0],
    });
  }
}

// === Search Engine ===
const invMove = (m) => m + 2 - (m % 3) * 2;
const _p1Path = allocU8(24); const p1Path = _p1Path.arr;
const _p2Path = allocU8(24); const p2Path = _p2Path.arr;
const _cpStack = allocU16(20); const cpStack = _cpStack.arr;
const _ussStack = allocU16(20); const ussStack = _ussStack.arr;
const _coStack = allocU16(20); const coStack = _coStack.arr;
const _edgeStack = allocU8(18 * 24); const edgeStack = Array.from({ length: 18 }, (_, i) => new Uint8Array(memBuf, _edgeStack.off + i * 24, 20));
const preStack = Array.from({ length: 6 }, () => U8(20));
const prePath = U8(6);
const preMvBuf = new Array(5);
const tmpB = U8(20);
let validCP = 0;
let validEdge = 0;

const NM1 = [];
const NM1_NONG1 = [];
for (let lf = 0; lf <= 6; lf++) {
  const arr = [];
  const ng1 = [];
  for (let g = 0; g < 6; g++) {
    if (lf < 6 && (g === lf || g === lf - 3)) continue;
    arr.push(g * 3, g * 3 + 1, g * 3 + 2);
    if (g % 3 !== 0) ng1.push(g * 3, g * 3 + 2);
  }
  NM1.push(U8(arr.length));
  NM1[lf].set(arr);
  NM1_NONG1.push(U8(ng1.length));
  NM1_NONG1[lf].set(ng1);
}

const NM1_SYM_MC = [];
const NM1_SYM_M = [];
const NM1_SYM_G = [];
for (let sy = 0; sy < 16; sy++) {
  const oS = sy * 18;
  for (let lf = 0; lf <= 6; lf++) {
    const ms = NM1[lf];
    const mcs = U8(ms.length);
    const gs = U8(ms.length);
    for (let i = 0; i < ms.length; i++) {
      mcs[i] = sM[oS + ms[i]];
      gs[i] = (ms[i] / 3) | 0;
    }
    NM1_SYM_MC.push(mcs);
    NM1_SYM_M.push(ms);
    NM1_SYM_G.push(gs);
  }
}

const NM2 = [];
for (let lf = 0; lf <= 6; lf++) {
  const arr = [];
  for (let k = 0; k < 10; k++) {
    const g = P2_FACE[k];
    if (lf < 6 && (g === lf || g === lf - 3)) continue;
    arr.push(k);
  }
  NM2.push(U8(arr.length));
  NM2[lf].set(arr);
}

let nInner = 0;
let nRm1 = 0;
let nLeaf = 0;
let nLeafPass = 0;
let nP2 = 0;
let nPre5 = 0;
let cost = 0;
const W_RM1 = 0.5;
const W_LEAF = 0.6;
const W_LEAF_PASS = 2.5;
const W_P2 = 0.4;
const W_PRE5 = 0.35; // Fused zero-write pl=5 check

let curCube = null;
let curAx = 0;
let curInv = 0;
let curPreMv = null;
let curPl = 0;
let curD1 = 0;
let curLim = 0;
let stopLen = 14;
let maxD2Allowed = 10;

function recordSolution(d1, d2) {
  const total = d1 + d2 + curPl;
  if (total >= curCube.bestLen) return;
  const q = new Array(total);
  for (let i = 0; i < d1; i++) q[i] = p1Path[i];
  for (let i = 0; i < d2; i++) q[d1 + i] = P2_MOVES[p2Path[i]];
  for (let i = 0; i < curPl; i++) q[d1 + d2 + i] = curPreMv[i];
  if (curInv) {
    q.reverse();
    for (let i = 0; i < total; i++) q[i] = invMove(q[i]);
  }
  for (let k = 0; k < curAx; k++) {
    for (let i = 0; i < total; i++) {
      const m = q[i];
      q[i] = AX[(m / 3) | 0] * 3 + (m % 3);
    }
  }
  curCube.bestLen = total;
  curCube.bestMoves = q;
}


// === Compact WASM Tables for NM1_SYM, NM2, M_EDGE, FACT ===
const _nm1Len = allocU8(112);
const _nm1Mc = allocU8(112 * 18);
const _nm1M = allocU8(112 * 18);
const _nm1G = allocU8(112 * 18);
for (let k = 0; k < 112; k++) {
  const mcs = NM1_SYM_MC[k], ms = NM1_SYM_M[k], gs = NM1_SYM_G[k];
  _nm1Len.arr[k] = ms.length;
  for (let i = 0; i < ms.length; i++) {
    _nm1Mc.arr[k * 18 + i] = mcs[i];
    _nm1M.arr[k * 18 + i] = ms[i];
    _nm1G.arr[k * 18 + i] = gs[i];
  }
}
const _nm2Len = allocU8(7);
const _nm2K = allocU8(7 * 10);
const _p2Face = allocU8(10);
for (let k = 0; k < 10; k++) _p2Face.arr[k] = P2_FACE[k];
for (let lf = 0; lf <= 6; lf++) {
  _nm2Len.arr[lf] = NM2[lf].length;
  for (let i = 0; i < NM2[lf].length; i++) _nm2K.arr[lf * 10 + i] = NM2[lf][i];
}
const _m20 = allocU8(18 * 24);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 20; i++) _m20.arr[m * 24 + i] = M[m][i];
}
const _ng1Len = allocU8(7);
const _ng1M = allocU8(7 * 10);
for (let lf = 0; lf <= 6; lf++) {
  _ng1Len.arr[lf] = NM1_NONG1[lf].length;
  for (let i = 0; i < NM1_NONG1[lf].length; i++) _ng1M.arr[lf * 10 + i] = NM1_NONG1[lf][i];
}
const _wPreSt = allocU8(6 * 24);
const _wPrePath = allocU8(8);
const P5_MAX = 1048576;
const _p5Meta = allocI32(P5_MAX);
const _p5Coord = allocI32(P5_MAX);
const _p5Pr = allocU8(P5_MAX);
const _wPreSt6 = allocU8(7 * 24);
const _wPrePath6 = allocU8(8);
const P6_MAX = 65536;
const _p6Moves = allocI32(P6_MAX);
const _p6Coord = allocI32(P6_MAX);
const _p6Pr = allocU8(P6_MAX);
const P4_MAX = 327680;
const _p4Meta = allocI32(P4_MAX);
const _p4Coord = allocI32(P4_MAX);
const _p4Pr = allocU8(P4_MAX);
const _p4Co = allocU16(P4_MAX);
const _mEdge = allocU8(18 * 16);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 12; i++) _mEdge.arr[m * 16 + i] = M[m][8 + i] & 15;
}
const _fact7 = allocI32(8);
_fact7.arr.set([5040, 720, 120, 24, 6, 2, 1, 1]);
const _pop8 = allocU8(256);
for (let i = 0; i < 256; i++) {
  let x = i, c = 0; while (x) { c += x & 1; x >>= 1; } _pop8.arr[i] = c;
}

// Build WASM module: dfsP2, checkLeaf, dfsP1
const wm = new WasmModule();
wm.importMemory('e', 'm', WASM_PAGES, WASM_PAGES);
const fnOnSol = wm.importFunc('e', 'onSol', [I32, I32], []);

// Globals
const G_COST = wm.addGlobal(0);       // scaled by 10 (i32)
const G_LIM = wm.addGlobal(0);        // scaled by 10 (i32)
const G_BEST = wm.addGlobal(99);
const G_STOP = wm.addGlobal(14);
const G_D1 = wm.addGlobal(0);
const G_PL = wm.addGlobal(0);
const G_MAXD2 = wm.addGlobal(10);
const G_VCP = wm.addGlobal(0);
const G_VEDGE = wm.addGlobal(0);
const G_VUSS = wm.addGlobal(0);
const G_NINNER = wm.addGlobal(0);
const G_NRM1 = wm.addGlobal(0);
const G_NLEAF = wm.addGlobal(0);
const G_NLEAFP = wm.addGlobal(0);
const G_NP2 = wm.addGlobal(0);
const G_P5CNT = wm.addGlobal(0);
const G_P6CNT = wm.addGlobal(0);
const G_NPRE6 = wm.addGlobal(0);
const G_P4CNT = wm.addGlobal(0);
const G_NPRE5 = wm.addGlobal(0);

const OFF_P = _P.off;
const OFF_B8 = _B8.off;
const OFF_FS = _fS.off;
const OFF_TM = _tM.off;
const OFF_TC = _tC.off;
const OFF_SU = _sUTab.off;
const OFF_CLMIN = _clMinPr.off;
const OFF_RM1F = _rm1Face.off;
const OFF_RM1A = _rm1MoveA.off;
const OFF_RM1B = _rm1MoveB.off;
const OFF_NM1LEN = _nm1Len.off;
const OFF_NM1MC = _nm1Mc.off;
const OFF_NM1M = _nm1M.off;
const OFF_NM1G = _nm1G.off;
const OFF_CPM18 = _cpMove18.off;
const OFF_USSM18 = _ussMove18.off;
const OFF_CPM = _cpMove.off;
const OFF_EPM = _epMove.off;
const OFF_SPM = _spMove.off;
const OFF_CPSP = _cpSpPrun.off;
const OFF_EPSP = _epSpPrun.off;
const OFF_NM2LEN = _nm2Len.off;
const OFF_NM2K = _nm2K.off;
const OFF_P2F = _p2Face.off;
const OFF_MEDGE = _mEdge.off;
const OFF_FACT7 = _fact7.off;
const OFF_POP8 = _pop8.off;
const OFF_P1PATH = _p1Path.off;
const OFF_P2PATH = _p2Path.off;
const OFF_CPST = _cpStack.off;
const OFF_USSST = _ussStack.off;
const OFF_EST = _edgeStack.off;
const OFF_COST = _coStack.off;
const OFF_CPR = _cpR.off;
const OFF_HC = _HC.off;

// Pre-declare function indices:
// 0 = onSol (import)
// 1 = dfsP2(cp, ep, sp, rem, lf, dp) -> i32
// 2 = checkLeaf(lf) -> void
// 3 = dfsP1(cl, tw, sy, rm, lf) -> void
// 4 = runDfsP1(cl, tw, sy, d1, pl, best, stop, maxD2, lim10, cost10) -> i32 (returns new cost10)
const FN_DFSP2 = 1;
const FN_CHECKLEAF = 2;
const FN_DFSP1 = 3;

// 1: dfsP2(cp=0, ep=1, sp=2, rem=3, lf=4, dp=5) -> i32
wm.addFunc([I32, I32, I32, I32, I32, I32], [I32], 12, (c) => {
  // locals: 6=oC, 7=oE, 8=oS, 9=r1, 10=len, 11=i, 12=k, 13=cp2, 14=sp2, 15=ep2, 16=baseK, 17=tmp
  c.gget(G_NP2).i32c(1).add().gset(G_NP2);
  c.gget(G_COST).i32c(4).add().gset(G_COST);
  // if (rem === 0) return (cp|ep|sp) === 0
  c.get(3).eqz().if_();
  c.get(0).get(1).or().get(2).or().eqz().ret();
  c.end();
  // oC = cp*10, oE = ep*10, oS = sp*10, r1 = rem-1
  c.get(0).i32c(10).mul().set(6);
  c.get(1).i32c(10).mul().set(7);
  c.get(2).i32c(10).mul().set(8);
  c.get(3).i32c(1).sub().set(9);
  c.get(4).load8u(OFF_NM2LEN).set(10);
  c.get(4).i32c(10).mul().set(16);
  c.i32c(0).set(11);
  c.block();
  c.loop();
    c.get(11).get(10).geu().brIf(1);
    c.get(16).get(11).add().load8u(OFF_NM2K).set(12); // k
    // cp2 = cpMove[oC + k]
    c.get(6).get(12).add().i32c(1).shl().load16u(OFF_CPM).set(13);
    // sp2 = spMove[oS + k]
    c.get(8).get(12).add().load8u(OFF_SPM).set(14);
    // if (cpSpPrun[cp2*24 + sp2] > r1) continue
    c.get(13).i32c(24).mul().get(14).add().load8u(OFF_CPSP).get(9).gtu().if_();
      c.get(11).i32c(1).add().set(11);
      c.br(1);
    c.end();
    // ep2 = epMove[oE + k]
    c.get(7).get(12).add().i32c(1).shl().load16u(OFF_EPM).set(15);
    c.get(15).i32c(24).mul().get(14).add().load8u(OFF_EPSP).get(9).gtu().if_();
      c.get(11).i32c(1).add().set(11);
      c.br(1);
    c.end();
    // p2Path[dp] = k
    c.get(5).get(12).store8(OFF_P2PATH);
    // if (r1 === 0)
    c.get(9).eqz().if_();
      c.get(13).get(15).or().get(14).or().eqz().if_();
        c.i32c(1).ret();
      c.end();
    c.else_();
      c.get(13).get(15).get(14).get(9).get(12).load8u(OFF_P2F).get(5).i32c(1).add().call(FN_DFSP2).if_();
        c.i32c(1).ret();
      c.end();
    c.end();
    // if (cost >= curLim) return 0
    c.gget(G_COST).gget(G_LIM).ges().if_();
      c.i32c(0).ret();
    c.end();
    c.get(11).i32c(1).add().set(11);
    c.br(0);
  c.end();
  c.end();
  c.i32c(0);
});

// 2: checkLeaf(lf=0) -> void
wm.addFunc([I32], [], 16, (c) => {
  // locals: 1=maxD2, 2=cp, 3=uss, 4=i, 5=m, 6=h1, 7=ep, 8=h2, 9=h0, 10=d2, 11=srcOff, 12=dstOff, 13=mOff, 14=j, 15=used, 16=v
  c.gget(G_NLEAF).i32c(1).add().gset(G_NLEAF);
  c.gget(G_COST).i32c(6).add().gset(G_COST);
  // maxD2 = min(maxD2Allowed, bestLen - 1 - curD1 - curPl)
  c.gget(G_BEST).i32c(1).sub().gget(G_D1).sub().gget(G_PL).sub().tee(1);
  c.gget(G_MAXD2).lts().if_();
  c.else_();
    c.gget(G_MAXD2).set(1);
  c.end();
  c.get(1).i32c(0).lts().if_(); c.ret(); c.end();

  // Lazy CP propagation (from G_VCP)
  c.gget(G_VCP).set(4);
  c.get(4).i32c(1).shl().load16u(OFF_CPST).set(2);
  c.block();
  c.loop();
    c.get(4).gget(G_D1).geu().brIf(1);
    c.get(4).load8u(OFF_P1PATH).set(5);
    c.get(2).i32c(18).mul().get(5).add().i32c(1).shl().load16u(OFF_CPM18).set(2);
    c.get(4).i32c(1).add().tee(4);
    c.i32c(1).shl().get(2).store16(OFF_CPST);
    c.br(0);
  c.end();
  c.end();
  c.gget(G_D1).gset(G_VCP);

  // Lazy USS propagation (from G_VUSS)
  c.gget(G_VUSS).set(4);
  c.get(4).i32c(1).shl().load16u(OFF_USSST).set(3);
  c.block();
  c.loop();
    c.get(4).gget(G_D1).geu().brIf(1);
    c.get(4).load8u(OFF_P1PATH).set(5);
    c.get(3).i32c(18).mul().get(5).add().i32c(1).shl().load16u(OFF_USSM18).set(3);
    c.get(4).i32c(1).add().tee(4);
    c.i32c(1).shl().get(3).store16(OFF_USSST);
    c.br(0);
  c.end();
  c.end();
  c.gget(G_D1).gset(G_VUSS);

  // h1 = cpSpPrun[cp*24 + uss]
  c.get(2).i32c(24).mul().get(3).add().load8u(OFF_CPSP).tee(6);
  c.get(1).gts().if_(); c.ret(); c.end();

  c.gget(G_NLEAFP).i32c(1).add().gset(G_NLEAFP);
  c.gget(G_COST).i32c(25).add().gset(G_COST);

  // Lazy edge propagation: for (i = validEdge; i < curD1; i++) mlEdges(edgeStack[i], M[p1Path[i]], edgeStack[i+1])
  c.gget(G_VEDGE).set(4);
  c.block();
  c.loop();
    c.get(4).gget(G_D1).geu().brIf(1);
    c.get(4).i32c(24).mul().i32c(OFF_EST + 8).add().set(11); // srcOff (points to byte 8 of edgeStack[i])
    c.get(11).i32c(24).add().set(12); // dstOff
    c.get(4).load8u(OFF_P1PATH).i32c(16).mul().i32c(OFF_MEDGE).add().set(13); // mOff
    // 12 edges
    c.i32c(0).set(14);
    c.block();
    c.loop();
      c.get(14).i32c(12).geu().brIf(1);
      // dst[j] = src[mEdge[j]] & 15 (we only need permutation for perm8ToIdx!)
      c.get(12).get(14).add();
      c.get(11).get(13).get(14).add().load8u(0).add().load8u(0).i32c(15).and();
      c.store8(0);
      c.get(14).i32c(1).add().set(14);
      c.br(0);
    c.end();
    c.end();
    c.get(4).i32c(1).add().set(4);
    c.br(0);
  c.end();
  c.end();
  c.gget(G_D1).gset(G_VEDGE);

  // ep = perm8ToIdx(edgeStack[curD1], 8)
  c.gget(G_D1).i32c(24).mul().i32c(OFF_EST + 8).add().set(11);
  c.i32c(0).set(7);  // ep
  c.i32c(0).set(15); // used mask
  c.i32c(0).set(14); // j = 0..6
  c.block();
  c.loop();
    c.get(14).i32c(7).geu().brIf(1);
    c.get(11).get(14).add().load8u(0).i32c(7).and().set(16); // v = arr[j] & 7
    // bit = 1 << v; c = v - pop8[used & (bit - 1)]
    c.get(16).get(15).i32c(1).get(16).shl().i32c(1).sub().and().load8u(OFF_POP8).sub();
    c.get(14).i32c(2).shl().load32(OFF_FACT7).mul();
    c.get(7).add().set(7);
    c.get(15).i32c(1).get(16).shl().or().set(15);
    c.get(14).i32c(1).add().set(14);
    c.br(0);
  c.end();
  c.end();

  // h2 = epSpPrun[ep*24 + uss]; h0 = max(h1, h2)
  c.get(7).i32c(24).mul().get(3).add().load8u(OFF_EPSP).set(8);
  c.get(6).get(8).get(6).get(8).gtu().select().set(9);
  c.get(9).get(1).gts().if_(); c.ret(); c.end();

  // if (h0 === 0)
  c.get(9).eqz().if_();
    c.get(2).get(7).or().get(3).or().eqz().if_();
      c.gget(G_D1).i32c(0).call(fnOnSol);
    c.end();
    c.ret();
  c.end();

  // for (d2 = h0; d2 <= maxD2 && curD1 + curPl + d2 < bestLen && cost < curLim; d2++)
  c.get(9).set(10);
  c.block();
  c.loop();
    c.get(10).get(1).gts().brIf(1);
    c.gget(G_D1).gget(G_PL).add().get(10).add().gget(G_BEST).ges().brIf(1);
    c.gget(G_COST).gget(G_LIM).ges().brIf(1);
    c.get(2).get(7).get(3).get(10).get(0).i32c(0).call(FN_DFSP2).if_();
      c.gget(G_D1).get(10).call(fnOnSol);
      c.ret();
    c.end();
    c.get(10).i32c(1).add().set(10);
    c.br(0);
  c.end();
  c.end();
});

// 3: dfsP1(cl=0, tw=1, sy=2, rm=3, lf=4) -> void
wm.addFunc([I32, I32, I32, I32, I32], [], 18, (c) => {
  // locals: 5=dp, 6=oF, 7=oT, 8=key, 9=len, 10=i, 11=mc, 12=r, 13=c2, 14=s2, 15=t2, 16=x, 17=r1, 18=sy2, 19=g1, 20=g2, 21=baseNM, 22=dp1
  // if (rm === 0) { checkLeaf(lf); return; }
  c.get(3).eqz().if_();
    c.get(4).call(FN_CHECKLEAF);
    c.ret();
  c.end();

  c.gget(G_D1).get(3).sub().set(5); // dp = curD1 - rm

  // hCorner (3MB Sym16 corner CP*CO lower bound): remMax = bestLen - 1 - curPl - dp
  // Only active when remMax <= 9 (bottom of search tree where 99% of nodes live!)
  c.gget(G_BEST).i32c(1).sub().gget(G_PL).sub().get(5).sub().tee(16); // local 16 = remMax
  c.i32c(9).les().if_();
    // Advance cpStack & coStack from validCP to dp (ussStack stays lazy for checkLeaf!)
    c.gget(G_VCP).set(10); // i = validCP
    c.get(10).i32c(1).shl().load16u(OFF_CPST).set(13);  // cp
    c.get(10).i32c(1).shl().load16u(OFF_COST).set(15);  // co
    c.block();
    c.loop();
      c.get(10).get(5).geu().brIf(1);
      c.get(10).load8u(OFF_P1PATH).set(11); // m
      c.get(13).i32c(18).mul().get(11).add().i32c(1).shl().load16u(OFF_CPM18).set(13);
      c.get(15).i32c(18).mul().get(11).add().i32c(1).shl().load16u(OFF_TM).set(15);
      c.get(10).i32c(1).add().tee(10);
      c.i32c(1).shl().tee(12);
      c.get(13).store16(OFF_CPST);
      c.get(12).get(15).store16(OFF_COST);
      c.br(0);
    c.end();
    c.end();
    c.get(5).gset(G_VCP);
    c.gget(G_COST).i32c(5).add().gset(G_COST);
    // Lookup HC[ (cpR[cp]>>>4)*T + tC[co*16 + (cpR[cp]&15)] ] > remMax -> prune!
    c.get(13).i32c(2).shl().load32(OFF_CPR).tee(12);
    c.i32c(4).shru().i32c(T).mul();
    c.get(15).i32c(4).shl().get(12).i32c(15).and().add().i32c(1).shl().load16u(OFF_TC).add().tee(12);
    c.i32c(1).shru().load8u(OFF_HC).get(12).i32c(1).and().i32c(2).shl().shru().i32c(15).and();
    c.get(16).gts().if_();
      c.ret();
    c.end();
  c.end();

  // if (rm === 1)
  c.get(3).i32c(1).eq().if_();
    c.gget(G_NRM1).i32c(1).add().gset(G_NRM1);
    c.gget(G_COST).i32c(5).add().gset(G_COST);
    c.get(2).load8u(OFF_RM1F).set(20); // g = rm1Face[sy]
    c.get(4).i32c(6).ltu().if_();
      c.get(20).get(4).eq().get(20).get(4).i32c(3).sub().eq().or().if_();
        c.ret();
      c.end();
    c.end();
    c.gget(G_VCP).get(5).gts().if_(); c.get(5).gset(G_VCP); c.end();
    c.gget(G_VEDGE).get(5).gts().if_(); c.get(5).gset(G_VEDGE); c.end();
      c.gget(G_VUSS).get(5).gts().if_(); c.get(5).gset(G_VUSS); c.end();
    c.get(5).get(2).load8u(OFF_RM1A).store8(OFF_P1PATH);
    c.get(20).call(FN_CHECKLEAF);
    c.gget(G_BEST).gget(G_STOP).les().gget(G_BEST).gget(G_D1).gget(G_PL).add().les().or().gget(G_COST).gget(G_LIM).ges().or().if_(); c.ret(); c.end();
    c.gget(G_VCP).get(5).gts().if_(); c.get(5).gset(G_VCP); c.end();
    c.gget(G_VEDGE).get(5).gts().if_(); c.get(5).gset(G_VEDGE); c.end();
      c.gget(G_VUSS).get(5).gts().if_(); c.get(5).gset(G_VUSS); c.end();
    c.get(5).get(2).load8u(OFF_RM1B).store8(OFF_P1PATH);
    c.get(20).call(FN_CHECKLEAF);
    c.ret();
  c.end();

  c.gget(G_NINNER).i32c(1).add().gset(G_NINNER);
  c.gget(G_COST).i32c(10).add().gset(G_COST);
  c.gget(G_COST).gget(G_LIM).ges().if_(); c.ret(); c.end();

  c.get(0).i32c(18).mul().set(6); // oF
  c.get(1).i32c(18).mul().set(7); // oT
  c.get(2).i32c(7).mul().get(4).add().tee(8); // key = sy*7 + lf
  c.load8u(OFF_NM1LEN).set(9); // len
  c.get(8).i32c(18).mul().set(21); // baseNM = key * 18

  // if (rm === 2)
  c.get(3).i32c(2).eq().if_();
    c.get(5).i32c(1).add().set(22); // dp1
    c.i32c(0).set(10);
    c.block();
    c.loop();
      c.get(10).get(9).geu().brIf(1);
      c.get(21).get(10).add().load8u(OFF_NM1MC).set(11); // mc
      c.get(6).get(11).add().i32c(2).shl().load32(OFF_FS).tee(12); // r
      c.i32c(4).shru().i32c(CL1).ne().if_();
        c.get(10).i32c(1).add().set(10); c.br(1);
      c.end();
      c.get(12).i32c(15).and().set(14); // s2
      c.get(7).get(11).add().i32c(1).shl().load16u(OFF_TM).i32c(4).shl().get(14).add().i32c(1).shl().load16u(OFF_TC).i32c(TW1).ne().if_();
        c.get(10).i32c(1).add().set(10); c.br(1);
      c.end();
      c.get(14).i32c(4).shl().get(2).or().load8u(OFF_SU).set(18); // sy2
      c.get(21).get(10).add().load8u(OFF_NM1G).set(19); // g1
      c.get(18).load8u(OFF_RM1F).set(20); // g2
      c.gget(G_NRM1).i32c(1).add().gset(G_NRM1);
      c.gget(G_COST).i32c(5).add().gset(G_COST);
      c.get(20).get(19).eq().get(20).get(19).i32c(3).sub().eq().or().if_();
        c.get(10).i32c(1).add().set(10); c.br(1);
      c.end();
      c.gget(G_VCP).get(5).gts().if_(); c.get(5).gset(G_VCP); c.end();
      c.gget(G_VEDGE).get(5).gts().if_(); c.get(5).gset(G_VEDGE); c.end();
      c.gget(G_VUSS).get(5).gts().if_(); c.get(5).gset(G_VUSS); c.end();
      c.get(5).get(21).get(10).add().load8u(OFF_NM1M).store8(OFF_P1PATH);
      c.get(22).get(18).load8u(OFF_RM1A).store8(OFF_P1PATH);
      c.get(20).call(FN_CHECKLEAF);
      c.gget(G_BEST).gget(G_STOP).les().gget(G_BEST).gget(G_D1).gget(G_PL).add().les().or().gget(G_COST).gget(G_LIM).ges().or().if_(); c.ret(); c.end();
      c.gget(G_VCP).get(22).gts().if_(); c.get(22).gset(G_VCP); c.end();
      c.gget(G_VEDGE).get(22).gts().if_(); c.get(22).gset(G_VEDGE); c.end();
      c.gget(G_VUSS).get(22).gts().if_(); c.get(22).gset(G_VUSS); c.end();
      c.get(22).get(18).load8u(OFF_RM1B).store8(OFF_P1PATH);
      c.get(20).call(FN_CHECKLEAF);
      c.gget(G_BEST).gget(G_STOP).les().gget(G_BEST).gget(G_D1).gget(G_PL).add().les().or().gget(G_COST).gget(G_LIM).ges().or().if_(); c.ret(); c.end();
      c.get(10).i32c(1).add().set(10);
      c.br(0);
    c.end();
    c.end();
    c.ret();
  c.end();

  // rm >= 3
  c.get(3).i32c(1).sub().set(17); // r1 = rm - 1

  const emitBody = (mode) => {
    c.i32c(0).set(10);
    c.block();
    c.loop();
      c.get(10).get(9).geu().brIf(1);
      c.get(21).get(10).add().load8u(OFF_NM1MC).set(11);
      c.get(6).get(11).add().i32c(2).shl().load32(OFF_FS).tee(12);
      c.i32c(4).shru().set(13); // c2
      if (mode === 'le6') {
        c.get(13).load8u(OFF_CLMIN).get(17).gtu().if_();
          c.get(10).i32c(1).add().set(10); c.br(1);
        c.end();
      }
      c.get(12).i32c(15).and().set(14); // s2
      c.get(7).get(11).add().i32c(1).shl().load16u(OFF_TM).i32c(4).shl().get(14).add().i32c(1).shl().load16u(OFF_TC).set(15); // t2
      if (mode === 'gt8') {
        c.get(13).get(15).or().eqz().if_();
          c.get(10).i32c(1).add().set(10); c.br(1);
        c.end();
      } else {
        c.get(13).i32c(T).mul().get(15).add().tee(16); // x
        c.eqz().if_();
          c.get(10).i32c(1).add().set(10); c.br(1);
        c.end();
        if (mode === 'eq8') {
          c.get(16).i32c(3).shru().load8u(OFF_B8).i32c(1).get(16).i32c(7).and().shl().and().eqz().if_();
            c.get(10).i32c(1).add().set(10); c.br(1);
          c.end();
        } else {
          // P[x>>1] >> ((x&1)<<2) & 15 > r1
          c.get(16).i32c(1).shru().load8u(OFF_P).get(16).i32c(1).and().i32c(2).shl().shru().i32c(15).and().get(17).gtu().if_();
            c.get(10).i32c(1).add().set(10); c.br(1);
          c.end();
        }
      }
      c.gget(G_VCP).get(5).gts().if_(); c.get(5).gset(G_VCP); c.end();
      c.gget(G_VEDGE).get(5).gts().if_(); c.get(5).gset(G_VEDGE); c.end();
      c.gget(G_VUSS).get(5).gts().if_(); c.get(5).gset(G_VUSS); c.end();
      c.get(5).get(21).get(10).add().load8u(OFF_NM1M).store8(OFF_P1PATH);
      c.get(13).get(15).get(14).i32c(4).shl().get(2).or().load8u(OFF_SU).get(17).get(21).get(10).add().load8u(OFF_NM1G).call(FN_DFSP1);
      c.gget(G_BEST).gget(G_STOP).les().gget(G_BEST).gget(G_D1).gget(G_PL).add().les().or().gget(G_COST).gget(G_LIM).ges().or().if_(); c.ret(); c.end();
      c.get(10).i32c(1).add().set(10);
      c.br(0);
    c.end();
    c.end();
  };

  c.get(17).i32c(6).les().if_();
    emitBody('le6');
  c.else_();
    c.get(17).i32c(7).eq().if_();
      emitBody('eq7');
    c.else_();
      c.get(17).i32c(8).eq().if_();
        emitBody('eq8');
      c.else_();
        emitBody('gt8');
      c.end();
    c.end();
  c.end();
});

// 4: runDfsP1(cl, tw, sy, d1, pl, best, stop, maxD2, lim10, cost10) -> i32 (new cost10)
wm.addFunc([I32, I32, I32, I32, I32, I32, I32, I32, I32, I32], [I32], 0, (c) => {
  c.get(3).gset(G_D1);
  c.get(4).gset(G_PL);
  c.get(5).gset(G_BEST);
  c.get(6).gset(G_STOP);
  c.get(7).gset(G_MAXD2);
  c.get(8).gset(G_LIM);
  c.get(9).gset(G_COST);
  c.i32c(0).gset(G_VCP);
  c.i32c(0).gset(G_VEDGE);
  c.i32c(0).gset(G_VUSS);
  c.get(0).get(1).get(2).get(3).i32c(6).call(FN_DFSP1);
  c.gget(G_COST);
}, 'runDfsP1');

// 5: setBest(b) -> void
wm.addFunc([I32], [], 0, (c) => { c.get(0).gset(G_BEST); }, 'setBest');
// 6: getStats(idx) -> i32
wm.addFunc([I32], [I32], 0, (c) => {
  c.get(0).eqz().if_(I32); c.gget(G_NINNER); c.else_();
  c.get(0).i32c(1).eq().if_(I32); c.gget(G_NRM1); c.else_();
  c.get(0).i32c(2).eq().if_(I32); c.gget(G_NLEAF); c.else_();
  c.get(0).i32c(3).eq().if_(I32); c.gget(G_NLEAFP); c.else_();
  c.gget(G_NP2);
  c.end(); c.end(); c.end(); c.end();
}, 'getStats');


const OFF_SM = _sm.off;
const OFF_R2 = _R2.off;
const OFF_M20 = _m20.off;
const OFF_NG1LEN = _ng1Len.off;
const OFF_NG1M = _ng1M.off;
const OFF_PREST = _wPreSt.off;
const OFF_PREPATH = _wPrePath.off;
const OFF_P5META = _p5Meta.off;
const OFF_P5COORD = _p5Coord.off;
const OFF_P5PR = _p5Pr.off;
const OFF_PREST6 = _wPreSt6.off;
const OFF_PREPATH6 = _wPrePath6.off;
const OFF_P6MOVES = _p6Moves.off;
const OFF_P6COORD = _p6Coord.off;
const OFF_P6PR = _p6Pr.off;
const OFF_P4META = _p4Meta.off;
const OFF_P4COORD = _p4Coord.off;
const OFF_P4PR = _p4Pr.off;
const OFF_P4CO = _p4Co.off;

const FN_SCANPRE5 = 7;

// 7: scanPre5Wasm(depth=0, lf=1, vi=2) -> void
wm.addFunc([I32, I32, I32], [], 18, (c) => {
  // locals: 3=aOff, 4=len, 5=mi, 6=m, 7=mcOff, 8=sMask, 9=fMask, 10=i, 11=x, 12=e, 13=r0, 14=cl, 15=sy, 16=twRaw, 17=idx, 18=pr, 19=basePack, 20=dstOff
  c.get(0).i32c(4).eq().if_();
    c.i32c(OFF_PREST + 4 * 24).set(3); // aOff = preStack[4]
    c.get(1).load8u(OFF_NG1LEN).set(4); // len
    // basePack = vi | (p0<<3) | (p1<<8) | (p2<<13) | (p3<<18)
    c.get(2)
      .i32c(0).load8u(OFF_PREPATH).i32c(3).shl().or()
      .i32c(1).load8u(OFF_PREPATH).i32c(8).shl().or()
      .i32c(2).load8u(OFF_PREPATH).i32c(13).shl().or()
      .i32c(3).load8u(OFF_PREPATH).i32c(18).shl().or()
      .set(19);
    c.i32c(0).set(5); // mi = 0..len-1
    c.block();
    c.loop();
      c.get(5).get(4).geu().brIf(1);
      c.gget(G_NPRE5).i32c(1).add().gset(G_NPRE5);
      c.get(1).i32c(10).mul().get(5).add().load8u(OFF_NG1M).set(6); // m
      c.get(6).i32c(24).mul().i32c(OFF_M20).add().set(7); // mcOff
      // 11 edges (i=8..18) for sMask & fMask
      c.i32c(0).set(8);
      c.i32c(0).set(9);
      c.i32c(8).set(10);
      c.block();
      c.loop();
        c.get(10).i32c(19).geu().brIf(1);
        c.get(3).get(10).add().load8u(0).set(11); // x = a[i]
        c.get(7).get(11).i32c(15).and().i32c(8).add().add().load8u(0).get(11).i32c(16).and().xor().set(12); // e
        c.get(8).i32c(1).shl().get(12).i32c(15).and().i32c(7).gtu().or().set(8);
        c.get(9).i32c(1).shl().get(12).i32c(4).shru().or().set(9);
        c.get(10).i32c(1).add().set(10);
        c.br(0);
      c.end();
      c.end();
      // 12th edge (i=19) for sMask only
      c.get(3).i32c(19).add().load8u(0).i32c(15).and().i32c(8).add().get(7).add().load8u(0).i32c(15).and().i32c(7).gtu();
      c.get(8).i32c(1).shl().or().set(8);
      // r0 = R2[sm[sMask]*E + fMask] - 16
      c.get(8).i32c(2).shl().load32(OFF_SM).i32c(E).mul().get(9).add().i32c(2).shl().load32(OFF_R2).i32c(16).sub().tee(13);
      c.i32c(4).shru().set(14); // cl
      c.get(13).i32c(15).and().set(15); // sy
      // 7 corners (i=0..6) for twRaw
      c.i32c(0).set(16);
      c.i32c(0).set(10);
      c.block();
      c.loop();
        c.get(10).i32c(7).geu().brIf(1);
        c.get(3).get(10).add().load8u(0).set(11);
        c.get(7).get(11).i32c(7).and().add().load8u(0).get(11).i32c(24).and().add().i32c(3).shru().tee(12);
        c.i32c(3).geu().if_();
          c.get(12).i32c(3).sub().set(12);
        c.end();
        c.get(16).i32c(3).mul().get(12).add().set(16);
        c.get(10).i32c(1).add().set(10);
        c.br(0);
      c.end();
      c.end();
      // tw = tC[twRaw*16 + sy]; idx = cl*T + tw
      c.get(16).i32c(4).shl().get(15).add().i32c(1).shl().load16u(OFF_TC).set(16);
      c.get(14).i32c(T).mul().get(16).add().set(17);
      // Check B8[idx>>>3]
      c.get(17).i32c(3).shru().load8u(OFF_B8).i32c(1).get(17).i32c(7).and().shl().and().if_();
        c.get(17).i32c(1).shru().load8u(OFF_P).get(17).i32c(1).and().i32c(2).shl().shru().i32c(15).and().set(18); // pr
        c.gget(G_P5CNT).tee(10);
        c.i32c(P5_MAX).ltu().if_();
          c.get(10).i32c(2).shl().get(19).get(6).i32c(23).shl().or().store32(OFF_P5META);
          c.get(10).i32c(2).shl().get(14).get(16).i32c(16).shl().or().get(15).i32c(28).shl().or().store32(OFF_P5COORD);
          c.get(10).get(18).store8(OFF_P5PR);
          c.get(10).i32c(1).add().gset(G_P5CNT);
        c.end();
      c.end();
      c.get(5).i32c(1).add().set(5);
      c.br(0);
    c.end();
    c.end();
    c.ret();
  c.end();

  // depth < 4: iterate NM1[lf] (sy=0 in NM1_SYM!)
  c.get(1).load8u(OFF_NM1LEN).set(4); // len
  c.get(0).i32c(24).mul().i32c(OFF_PREST).add().set(3); // srcOff
  c.get(3).i32c(24).add().set(20); // dstOff
  c.i32c(0).set(5);
  c.block();
  c.loop();
    c.get(5).get(4).geu().brIf(1);
    c.get(1).i32c(18).mul().get(5).add().load8u(OFF_NM1M).set(6); // m
    c.get(6).i32c(24).mul().i32c(OFF_M20).add().set(7); // mcOff
    // mlLeft(M[m], src, dst): 8 corners + 12 edges
    c.i32c(0).set(10);
    c.block();
    c.loop();
      c.get(10).i32c(8).geu().brIf(1);
      c.get(3).get(10).add().load8u(0).set(11); // x = src[i]
      c.get(7).get(11).i32c(7).and().add().load8u(0).set(12); // y = mc[x & 7]
      c.get(12).get(11).i32c(24).and().add().i32c(3).shru().tee(13); // o
      c.i32c(3).geu().if_(); c.get(13).i32c(3).sub().set(13); c.end();
      c.get(20).get(10).add().get(12).i32c(7).and().get(13).i32c(3).shl().add().store8(0);
      c.get(10).i32c(1).add().set(10);
      c.br(0);
    c.end();
    c.end();
    c.i32c(8).set(10);
    c.block();
    c.loop();
      c.get(10).i32c(20).geu().brIf(1);
      c.get(3).get(10).add().load8u(0).set(11);
      c.get(20).get(10).add().get(7).get(11).i32c(15).and().i32c(8).add().add().load8u(0).get(11).i32c(16).and().xor().store8(0);
      c.get(10).i32c(1).add().set(10);
      c.br(0);
    c.end();
    c.end();
    c.get(0).get(6).store8(OFF_PREPATH);
    c.get(0).i32c(1).add().get(1).i32c(18).mul().get(5).add().load8u(OFF_NM1G).get(2).call(FN_SCANPRE5);
    c.get(5).i32c(1).add().set(5);
    c.br(0);
  c.end();
  c.end();
});

// 8: runScanPre5(vi) -> i32 (returns p5cnt)
wm.addFunc([I32], [I32], 0, (c) => {
  c.i32c(0).i32c(6).get(0).call(FN_SCANPRE5);
  c.gget(G_P5CNT);
}, 'runScanPre5');

// 9: resetP5() -> void
wm.addFunc([], [], 0, (c) => { c.i32c(0).gset(G_P5CNT); }, 'resetP5');
// 10: getNPre5() -> i32
wm.addFunc([], [I32], 0, (c) => { c.gget(G_NPRE5); }, 'getNPre5');
wm.addFunc([I32, I32, I32, I32, I32, I32, I32, I32, I32, I32], [I32], 0, (c) => {
  c.get(3).gset(G_D1);
  c.i32c(0).gset(G_PL);
  c.get(5).gset(G_BEST);
  c.get(6).gset(G_STOP);
  c.get(7).gset(G_MAXD2);
  c.get(8).gset(G_LIM);
  c.get(9).gset(G_COST);
  c.i32c(1).gset(G_VCP);
  c.i32c(1).gset(G_VEDGE);
  c.i32c(1).gset(G_VUSS);
  c.get(0).get(1).get(2).get(3).i32c(1).sub().get(4).call(FN_DFSP1);
  c.gget(G_COST);
}, 'runDfsP1From1');
const FN_SCANPRE6 = 12;

// 11: scanPre6Wasm(depth=0, lf=1) -> void (per-view, keeps pr <= 7!)
wm.addFunc([I32, I32], [], 19, (c) => {
  // locals: 2=aOff, 3=len, 4=mi, 5=m, 6=mcOff, 7=sMask, 8=fMask, 9=i, 10=x, 11=e, 12=r0, 13=cl, 14=sy, 15=twRaw, 16=idx, 17=pr, 18=basePack, 19=dstOff, 20=tmp
  c.get(0).i32c(5).eq().if_();
    c.i32c(OFF_PREST6 + 5 * 24).set(2);
    c.get(1).load8u(OFF_NG1LEN).set(3);
    c.i32c(0).load8u(OFF_PREPATH6)
      .i32c(1).load8u(OFF_PREPATH6).i32c(5).shl().or()
      .i32c(2).load8u(OFF_PREPATH6).i32c(10).shl().or()
      .i32c(3).load8u(OFF_PREPATH6).i32c(15).shl().or()
      .i32c(4).load8u(OFF_PREPATH6).i32c(20).shl().or()
      .set(18);
    c.i32c(0).set(4);
    c.block(); c.loop();
      c.get(4).get(3).geu().brIf(1);
      c.gget(G_NPRE6).i32c(1).add().gset(G_NPRE6);
      c.get(1).i32c(10).mul().get(4).add().load8u(OFF_NG1M).set(5);
      c.get(5).i32c(24).mul().i32c(OFF_M20).add().set(6);
      c.i32c(0).set(7); c.i32c(0).set(8); c.i32c(8).set(9);
      c.block(); c.loop();
        c.get(9).i32c(19).geu().brIf(1);
        c.get(2).get(9).add().load8u(0).set(10);
        c.get(6).get(10).i32c(15).and().i32c(8).add().add().load8u(0).get(10).i32c(16).and().xor().set(11);
        c.get(7).i32c(1).shl().get(11).i32c(15).and().i32c(7).gtu().or().set(7);
        c.get(8).i32c(1).shl().get(11).i32c(4).shru().or().set(8);
        c.get(9).i32c(1).add().set(9); c.br(0);
      c.end(); c.end();
      c.get(2).i32c(19).add().load8u(0).i32c(15).and().i32c(8).add().get(6).add().load8u(0).i32c(15).and().i32c(7).gtu();
      c.get(7).i32c(1).shl().or().set(7);
      c.get(7).i32c(2).shl().load32(OFF_SM).i32c(E).mul().get(8).add().i32c(2).shl().load32(OFF_R2).i32c(16).sub().tee(12);
      c.i32c(4).shru().set(13);
      c.get(13).load8u(OFF_CLMIN).i32c(7).gtu().if_();
        c.get(4).i32c(1).add().set(4); c.br(1);
      c.end();
      c.get(12).i32c(15).and().set(14);
      c.i32c(0).set(15); c.i32c(0).set(9);
      c.block(); c.loop();
        c.get(9).i32c(7).geu().brIf(1);
        c.get(2).get(9).add().load8u(0).set(10);
        c.get(6).get(10).i32c(7).and().add().load8u(0).get(10).i32c(24).and().add().i32c(3).shru().tee(11);
        c.i32c(3).geu().if_(); c.get(11).i32c(3).sub().set(11); c.end();
        c.get(15).i32c(3).mul().get(11).add().set(15);
        c.get(9).i32c(1).add().set(9); c.br(0);
      c.end(); c.end();
      c.get(15).i32c(4).shl().get(14).add().i32c(1).shl().load16u(OFF_TC).set(15);
      c.get(13).i32c(T).mul().get(15).add().set(16);
      c.get(16).i32c(3).shru().load8u(OFF_B8).i32c(1).get(16).i32c(7).and().shl().and().if_();
        c.get(16).i32c(1).shru().load8u(OFF_P).get(16).i32c(1).and().i32c(2).shl().shru().i32c(15).and().tee(17);
        c.i32c(7).les().if_();
          c.gget(G_P6CNT).tee(9);
          c.i32c(P6_MAX).ltu().if_();
            c.get(9).i32c(2).shl().get(18).get(5).i32c(25).shl().or().store32(OFF_P6MOVES);
            c.get(9).i32c(2).shl().get(13).get(15).i32c(16).shl().or().get(14).i32c(28).shl().or().store32(OFF_P6COORD);
            c.get(9).get(17).store8(OFF_P6PR);
            c.get(9).i32c(1).add().gset(G_P6CNT);
          c.end();
        c.end();
      c.end();
      c.get(4).i32c(1).add().set(4); c.br(0);
    c.end(); c.end();
    c.ret();
  c.end();

  c.get(1).load8u(OFF_NM1LEN).set(3);
  c.get(0).i32c(24).mul().i32c(OFF_PREST6).add().set(2);
  c.get(2).i32c(24).add().set(19);
  c.i32c(0).set(4);
  c.block(); c.loop();
    c.get(4).get(3).geu().brIf(1);
    c.get(1).i32c(18).mul().get(4).add().load8u(OFF_NM1M).set(5);
    c.get(5).i32c(24).mul().i32c(OFF_M20).add().set(6);
    c.i32c(0).set(9);
    c.block(); c.loop();
      c.get(9).i32c(8).geu().brIf(1);
      c.get(2).get(9).add().load8u(0).set(10);
      c.get(6).get(10).i32c(7).and().add().load8u(0).set(11);
      c.get(11).get(10).i32c(24).and().add().i32c(3).shru().tee(12);
      c.i32c(3).geu().if_(); c.get(12).i32c(3).sub().set(12); c.end();
      c.get(19).get(9).add().get(11).i32c(7).and().get(12).i32c(3).shl().add().store8(0);
      c.get(9).i32c(1).add().set(9); c.br(0);
    c.end(); c.end();
    c.i32c(8).set(9);
    c.block(); c.loop();
      c.get(9).i32c(20).geu().brIf(1);
      c.get(2).get(9).add().load8u(0).set(10);
      c.get(19).get(9).add().get(6).get(10).i32c(15).and().i32c(8).add().add().load8u(0).get(10).i32c(16).and().xor().store8(0);
      c.get(9).i32c(1).add().set(9); c.br(0);
    c.end(); c.end();
    c.get(0).get(5).store8(OFF_PREPATH6);
    c.get(0).i32c(1).add().get(1).i32c(18).mul().get(4).add().load8u(OFF_NM1G).call(FN_SCANPRE6);
    c.get(4).i32c(1).add().set(4); c.br(0);
  c.end(); c.end();
});

wm.addFunc([], [I32], 0, (c) => { c.i32c(0).gset(G_P6CNT); c.i32c(0).i32c(6).call(FN_SCANPRE6); c.gget(G_P6CNT); }, 'runScanPre6');
wm.addFunc([], [I32], 0, (c) => { c.gget(G_NPRE6); }, 'getNPre6');

// 15: scanPre4(depth=0, lf=1, vi=2) -> void (keeps ALL pr <= 9!)
const FN_SCANPRE4 = 15;
wm.addFunc([I32, I32, I32], [], 19, (c) => {
  // locals: 3=srcOff, 4=len, 5=i, 6=m, 7=mcOff, 8=sMask, 9=fMask, 10=j, 11=x, 12=y, 13=r0, 14=cl, 15=sy, 16=twRaw/tw, 17=idx, 18=pr, 19=basePk, 20=dstOff, 21=twRawSave
  c.get(0).i32c(3).eq().if_();
    c.i32c(OFF_PREST + 3 * 24).set(3);
    // basePk = m0 | (m1<<5) | (m2<<10) | (vi<<20)
    c.i32c(0).load8u(OFF_PREPATH)
      .i32c(1).load8u(OFF_PREPATH).i32c(5).shl().or()
      .i32c(2).load8u(OFF_PREPATH).i32c(10).shl().or()
      .get(2).i32c(20).shl().or().set(19);
    c.get(1).load8u(OFF_NM1LEN).set(4);
    c.i32c(0).set(5);
    c.block();
    c.loop();
      c.get(5).get(4).geu().brIf(1);
      c.get(1).i32c(18).mul().get(5).add().load8u(OFF_NM1M).set(6); // m3
      // m3 becomes pre[0] (adjacent to Phase-2 G1), so skip G1 moves (f===0 || f===3 || m3%3===1)!
      c.get(6).i32c(3).divs().tee(13);
      c.eqz().get(13).i32c(3).eq().or().get(6).get(13).i32c(3).mul().sub().i32c(1).eq().or().if_();
        c.get(5).i32c(1).add().set(5); c.br(1);
      c.end();
      c.get(6).i32c(24).mul().i32c(OFF_M20).add().set(7); // mcOff
      c.i32c(0).set(8); c.i32c(0).set(9);
      c.i32c(8).set(10);
      c.block();
      c.loop();
        c.get(10).i32c(19).geu().brIf(1);
        c.get(3).get(10).add().load8u(0).set(11);
        c.get(7).get(11).i32c(15).and().i32c(8).add().add().load8u(0).set(12);
        c.get(8).i32c(1).shl().get(12).i32c(15).and().i32c(7).gtu().or().set(8);
        c.get(9).i32c(1).shl().get(12).get(11).xor().i32c(4).shru().i32c(1).and().or().set(9);
        c.get(10).i32c(1).add().set(10); c.br(0);
      c.end(); c.end();
      c.get(3).i32c(19).add().load8u(0).i32c(15).and().i32c(8).add().get(7).add().load8u(0).i32c(15).and().i32c(7).gtu();
      c.get(8).i32c(1).shl().or().set(8);
      c.get(8).i32c(2).shl().load32(OFF_SM).i32c(E).mul().get(9).add().i32c(2).shl().load32(OFF_R2).i32c(16).sub().tee(13);
      c.i32c(4).shru().set(14); // cl
      c.get(13).i32c(15).and().set(15); // sy
      c.i32c(0).set(16);
      c.i32c(0).set(10);
      c.block();
      c.loop();
        c.get(10).i32c(7).geu().brIf(1);
        c.get(3).get(10).add().load8u(0).set(11);
        c.get(7).get(11).i32c(7).and().add().load8u(0).get(11).i32c(24).and().add().i32c(3).shru().tee(12);
        c.i32c(3).geu().if_(); c.get(12).i32c(3).sub().set(12); c.end();
        c.get(16).i32c(3).mul().get(12).add().set(16);
        c.get(10).i32c(1).add().set(10); c.br(0);
      c.end(); c.end();
      c.get(16).set(21); // save raw co!
      c.get(16).i32c(4).shl().get(15).add().i32c(1).shl().load16u(OFF_TC).set(16); // tw
      c.get(14).i32c(T).mul().get(16).add().set(17); // idx
      c.get(17).i32c(1).shru().load8u(OFF_P).get(17).i32c(1).and().i32c(2).shl().shru().i32c(15).and().set(18); // pr (0..9)
      c.gget(G_P4CNT).tee(10);
      c.i32c(P4_MAX).ltu().if_();
        c.get(10).i32c(2).shl().get(19).get(6).i32c(15).shl().or().store32(OFF_P4META);
        c.get(10).i32c(2).shl().get(14).get(16).i32c(16).shl().or().get(15).i32c(28).shl().or().store32(OFF_P4COORD);
        c.get(10).get(18).store8(OFF_P4PR);
        c.get(10).i32c(1).shl().get(21).store16(OFF_P4CO);
        c.get(10).i32c(1).add().gset(G_P4CNT);
      c.end();
      c.get(5).i32c(1).add().set(5); c.br(0);
    c.end(); c.end();
    c.ret();
  c.end();

  // depth < 3:
  c.get(1).load8u(OFF_NM1LEN).set(4);
  c.get(0).i32c(24).mul().i32c(OFF_PREST).add().set(3);
  c.get(3).i32c(24).add().set(20);
  c.i32c(0).set(5);
  c.block();
  c.loop();
    c.get(5).get(4).geu().brIf(1);
    c.get(1).i32c(18).mul().get(5).add().load8u(OFF_NM1M).set(6); // m

    c.get(6).i32c(24).mul().i32c(OFF_M20).add().set(7);
    c.i32c(0).set(10);
    c.block();
    c.loop();
      c.get(10).i32c(8).geu().brIf(1);
      c.get(3).get(10).add().load8u(0).set(11);
      c.get(7).get(11).i32c(7).and().add().load8u(0).set(12);
      c.get(12).get(11).i32c(24).and().add().i32c(3).shru().tee(13);
      c.i32c(3).geu().if_(); c.get(13).i32c(3).sub().set(13); c.end();
      c.get(20).get(10).add().get(12).i32c(7).and().get(13).i32c(3).shl().add().store8(0);
      c.get(10).i32c(1).add().set(10); c.br(0);
    c.end(); c.end();
    c.i32c(8).set(10);
    c.block();
    c.loop();
      c.get(10).i32c(20).geu().brIf(1);
      c.get(3).get(10).add().load8u(0).set(11);
      c.get(20).get(10).add().get(7).get(11).i32c(15).and().i32c(8).add().add().load8u(0).get(11).i32c(16).and().xor().store8(0);
      c.get(10).i32c(1).add().set(10); c.br(0);
    c.end(); c.end();
    c.get(0).get(6).store8(OFF_PREPATH);
    c.get(0).i32c(1).add().get(1).i32c(18).mul().get(5).add().load8u(OFF_NM1G).get(2).call(FN_SCANPRE4);
    c.get(5).i32c(1).add().set(5); c.br(0);
  c.end(); c.end();
});
wm.addFunc([I32], [I32], 0, (c) => { c.i32c(0).i32c(6).get(0).call(FN_SCANPRE4); c.gget(G_P4CNT); }, 'runScanPre4');
wm.addFunc([], [], 0, (c) => { c.i32c(0).gset(G_P4CNT); }, 'resetP4');
const wasmBytes = wm.build();
const wasmInst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), {
  e: {
    m: wasmMem,
    onSol(d1, d2) {
      recordSolution(d1, d2);
      wasmEx.setBest(curCube.bestLen);
    },
  },
});
const wasmEx = wasmInst.exports;

function dfsP1(cl, tw, sy, d1, lf) {
  const lim10 = Math.min(2_100_000_000, Math.floor(curLim * 10));
  const cost10 = Math.floor(cost * 10);
  const newCost10 = wasmEx.runDfsP1(cl, tw, sy, d1, curPl, curCube.bestLen, stopLen, maxD2Allowed, lim10, cost10);
  cost = newCost10 / 10;
}

// Compact lazy cache for pl=5 (pr <= 8 only, sorted by pr descending via buckets, zero re-scan!)
const p5TmpMeta = [];
const p5TmpCoord = [];
for (let p = 0; p <= 8; p++) {
  p5TmpMeta.push([]);
  p5TmpCoord.push([]);
}

function scanPre5(depth, lf, vi) {
  if (depth === 4) {
    const a = preStack[4];
    const moves = NM1_NONG1[lf];
    const len = moves.length;
    const basePack = vi | (prePath[0] << 3) | (prePath[1] << 8) | (prePath[2] << 13) | (prePath[3] << 18);
    // Hoist edge/corner reads from a
    const a8 = a[8], a9 = a[9], a10 = a[10], a11 = a[11], a12 = a[12], a13 = a[13];
    const a14 = a[14], a15 = a[15], a16 = a[16], a17 = a[17], a18 = a[18], a19 = a[19];
    const p8 = (a8 & 15) + 8, f8 = a8 & 16;
    const p9 = (a9 & 15) + 8, f9 = a9 & 16;
    const p10 = (a10 & 15) + 8, f10 = a10 & 16;
    const p11 = (a11 & 15) + 8, f11 = a11 & 16;
    const p12 = (a12 & 15) + 8, f12 = a12 & 16;
    const p13 = (a13 & 15) + 8, f13 = a13 & 16;
    const p14 = (a14 & 15) + 8, f14 = a14 & 16;
    const p15 = (a15 & 15) + 8, f15 = a15 & 16;
    const p16 = (a16 & 15) + 8, f16 = a16 & 16;
    const p17 = (a17 & 15) + 8, f17 = a17 & 16;
    const p18 = (a18 & 15) + 8, f18 = a18 & 16;
    const p19 = (a19 & 15) + 8;
    const c0p = a[0] & 7, c0o = a[0] & 24;
    const c1p = a[1] & 7, c1o = a[1] & 24;
    const c2p = a[2] & 7, c2o = a[2] & 24;
    const c3p = a[3] & 7, c3o = a[3] & 24;
    const c4p = a[4] & 7, c4o = a[4] & 24;
    const c5p = a[5] & 7, c5o = a[5] & 24;
    const c6p = a[6] & 7, c6o = a[6] & 24;

    for (let mi = 0; mi < len; mi++) {
      nPre5++;
      cost += 0.36;
      const m = moves[mi];
      const mc = M[m];
      let e, sMask = 0, fMask = 0;
      e = mc[p8] ^ f8;   sMask = (e & 15) > 7 ? 1 : 0; fMask = e >> 4;
      e = mc[p9] ^ f9;   sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p10] ^ f10; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p11] ^ f11; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p12] ^ f12; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p13] ^ f13; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p14] ^ f14; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p15] ^ f15; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p16] ^ f16; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p17] ^ f17; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p18] ^ f18; sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0); fMask = (fMask << 1) | (e >> 4);
      e = mc[p19];       sMask = (sMask << 1) | ((e & 15) > 7 ? 1 : 0);

      const r0 = R2[sm[sMask] * E + fMask] - 16;
      const cl = r0 >>> 4;
      const sy = r0 & 15;
      let o, twRaw;
      o = (mc[c0p] + c0o) >> 3; twRaw = o >= 3 ? o - 3 : o;
      o = (mc[c1p] + c1o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      o = (mc[c2p] + c2o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      o = (mc[c3p] + c3o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      o = (mc[c4p] + c4o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      o = (mc[c5p] + c5o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      o = (mc[c6p] + c6o) >> 3; twRaw = twRaw * 3 + (o >= 3 ? o - 3 : o);
      const tw = tC[twRaw * 16 + sy];
      const idx = cl * T + tw;
      if ((B8[idx >>> 3] & (1 << (idx & 7))) === 0) continue;
      const pr = (P[idx >> 1] >> ((idx & 1) << 2)) & 15;
      p5TmpMeta[pr].push(basePack | (m << 23));
      p5TmpCoord[pr].push(cl | (tw << 16) | (sy << 28));
    }
    return;
  }
  const moves = NM1[lf];
  const len = moves.length;
  for (let i = 0; i < len; i++) {
    const m = moves[i];
    mlLeft(M[m], preStack[depth], preStack[depth + 1]);
    prePath[depth] = m;
    scanPre5(depth + 1, (m / 3) | 0, vi);
  }
}

function getQ5(cx) {
  if (cx.q5Cache) return cx.q5Cache;
  wasmEx.resetP5();
  const nBefore = wasmEx.getNPre5();
  const pre0 = new Uint8Array(memBuf, OFF_PREST, 20);
  let total = 0;
  for (let vi = 0; vi < 6; vi++) {
    pre0.set(cx.views[vi].cc);
    total = wasmEx.runScanPre5(vi);
  }
  const dn = wasmEx.getNPre5() - nBefore;
  nPre5 += dn;
  cost += dn * 0.14; // Calibrated for WASM scanPre5 speed!

  // Bucket by (pr, vi) -> 54 buckets (9 pr * 6 vi), cap pr==8 at 24000/view, interleave vi=0..5 round-robin!
  const p5Pr = _p5Pr.arr;
  const p5Meta = _p5Meta.arr;
  const p5Coord = _p5Coord.arr;
  const bCnt = new Int32Array(54);
  const CAP8_PER_VIEW = 24000;
  for (let i = 0; i < total; i++) {
    const p = p5Pr[i];
    const vi = p5Meta[i] & 7;
    const b = p * 6 + vi;
    if (p < 8 || bCnt[b] < CAP8_PER_VIEW) bCnt[b]++;
  }
  const bOff = new Int32Array(54);
  const bCur = new Int32Array(54);
  let keepTotal = 0;
  for (let b = 0; b < 54; b++) { bOff[b] = keepTotal; bCur[b] = keepTotal; keepTotal += bCnt[b]; }
  const tmpIdx = new Int32Array(keepTotal);
  const seen = new Int32Array(54);
  for (let i = 0; i < total; i++) {
    const p = p5Pr[i];
    const vi = p5Meta[i] & 7;
    const b = p * 6 + vi;
    if (seen[b] < bCnt[b]) {
      tmpIdx[bCur[b]++] = i;
      seen[b]++;
    }
  }
  const meta = new Int32Array(keepTotal);
  const coord = new Int32Array(keepTotal);
  const prArr = U8(keepTotal);
  let dst = 0;
  for (let p = 8; p >= 0; p--) {
    const pos = [bOff[p*6], bOff[p*6+1], bOff[p*6+2], bOff[p*6+3], bOff[p*6+4], bOff[p*6+5]];
    const end = [pos[0]+bCnt[p*6], pos[1]+bCnt[p*6+1], pos[2]+bCnt[p*6+2], pos[3]+bCnt[p*6+3], pos[4]+bCnt[p*6+4], pos[5]+bCnt[p*6+5]];
    let active = true;
    while (active) {
      active = false;
      for (let vi = 0; vi < 6; vi++) {
        if (pos[vi] < end[vi]) {
          const src = tmpIdx[pos[vi]++];
          meta[dst] = p5Meta[src];
          coord[dst] = p5Coord[src];
          prArr[dst] = p;
          dst++;
          active = true;
        }
      }
    }
  }
  const q5 = { meta, coord, prArr, len: keepTotal };
  cx.q5Cache = q5;
  return q5;
}

const tmp5A = U8(20);
const tmp5B = U8(20);

function runPl5(cx, targetD1, d2Cap, sL, budget) {
  if (cx.bestLen <= sL || budget <= 0) return;
  const cur = cx.cursor5;
  if (cur[0] > targetD1) return;
  curCube = cx;
  curPl = 5;
  curPreMv = preMvBuf;
  stopLen = sL;
  maxD2Allowed = d2Cap;
  curLim = cost + budget;
  const q5 = getQ5(cx);
  const { meta, coord, prArr, len } = q5;

  for (let d1 = Math.max(cur[0], 5); d1 <= targetD1 && cx.bestLen > sL && cx.bestLen > d1 + 5 && cost < curLim; d1++) {
    curD1 = d1;
    const startI = d1 === cur[0] ? cur[1] : 0;
    let completed = true;
    for (let i = startI; i < len; i++) {
      const pr = prArr[i];
      if (pr > d1) continue;
      if (cx.bestLen <= sL || cx.bestLen <= d1 + 5 || cost >= curLim) {
        cur[0] = d1;
        cur[1] = i;
        completed = false;
        break;
      }
      const pk = meta[i];
      const vi = pk & 7;
      const m0 = (pk >>> 3) & 31;
      const m1 = (pk >>> 8) & 31;
      const m2 = (pk >>> 13) & 31;
      const m3 = (pk >>> 18) & 31;
      const m4 = (pk >>> 23) & 31;
      const cd = coord[i];
      const cl = cd & 0xffff;
      const tw = (cd >>> 16) & 0xfff;
      const sy = cd >>> 28;
      const v = cx.views[vi];
      curAx = v.ax;
      curInv = v.isInv;
      mlLeft(M[m0], v.cc, tmp5A);
      mlLeft(M[m1], tmp5A, tmp5B);
      mlLeft(M[m2], tmp5B, tmp5A);
      mlLeft(M[m3], tmp5A, tmp5B);
      mlLeft(M[m4], tmp5B, edgeStack[0]);
      cpStack[0] = perm8ToIdx(edgeStack[0], 0);
      ussStack[0] = gUSS(edgeStack[0]);
      coStack[0] = gT(edgeStack[0]);
      preMvBuf[0] = m4;
      preMvBuf[1] = m3;
      preMvBuf[2] = m2;
      preMvBuf[3] = m1;
      preMvBuf[4] = m0;
      validCP = 0;
      validEdge = 0;
      dfsP1(cl, tw, sy, d1, 6);
      if (cost >= curLim) {
        cur[0] = d1;
        cur[1] = i + 1;
        completed = false;
        break;
      }
    }
    if (completed) {
      cur[0] = d1 + 1;
      cur[1] = 0;
    }
  }
}

const preMv6 = new Array(6);
function runPl6(cx, d2Cap, sL, budget) {
  if (cx.bestLen <= sL || budget <= 0 || cx.cursor6 >= 6) return;
  curCube = cx;
  curPl = 6;
  curPreMv = preMv6;
  stopLen = sL;
  maxD2Allowed = d2Cap;
  const sliceLim = cost + budget;
  const pre6_0 = new Uint8Array(memBuf, OFF_PREST6, 20);
  const p6M = _p6Moves.arr, p6C = _p6Coord.arr, p6P = _p6Pr.arr;

  while (cx.cursor6 < 6 && cx.bestLen > sL && cost < sliceLim) {
    const vi = cx.cursor6;
    const v = cx.views[vi];
    const nBefore = wasmEx.getNPre6();
    pre6_0.set(v.cc);
    const total6 = wasmEx.runScanPre6();
    const dn = wasmEx.getNPre6() - nBefore;
    cost += dn * 0.30; // Calibrated: ~3.42M checks (~170ms) ≈ 0.85M cost!
    curAx = v.ax;
    curInv = v.isInv;
    // Search all pr <= 7 items at d1 = max(6, pr) .. 7 (only ~10ms per view!)
    const viewLim = Math.max(sliceLim, cost + 600_000);
    curLim = viewLim;
    for (let i = 0; i < total6 && cx.bestLen > sL && cost < viewLim; i++) {
      const pr = p6P[i];
      const pk = p6M[i];
      const m0 = pk & 31, m1 = (pk>>>5)&31, m2 = (pk>>>10)&31, m3 = (pk>>>15)&31, m4 = (pk>>>20)&31, m5 = (pk>>>25)&31;
      const cd = p6C[i];
      const cl = cd & 0xffff, tw = (cd>>>16)&0xfff, sy = cd>>>28;
      mlLeft(M[m0], v.cc, tmp5A);
      mlLeft(M[m1], tmp5A, tmp5B);
      mlLeft(M[m2], tmp5B, tmp5A);
      mlLeft(M[m3], tmp5A, tmp5B);
      mlLeft(M[m4], tmp5B, tmp5A);
      mlLeft(M[m5], tmp5A, edgeStack[0]);
      cpStack[0] = perm8ToIdx(edgeStack[0], 0);
      ussStack[0] = gUSS(edgeStack[0]);
      coStack[0] = gT(edgeStack[0]);
      preMv6[0]=m5; preMv6[1]=m4; preMv6[2]=m3; preMv6[3]=m2; preMv6[4]=m1; preMv6[5]=m0;
      for (let d1 = pr; d1 <= 7 && cx.bestLen > sL && cx.bestLen > d1 + 6 && cost < curLim; d1++) {
        curD1 = d1;
        validCP = 0; validEdge = 0;
        dfsP1(cl, tw, sy, d1, 6);
      }
    }
    cx.cursor6 = vi + 1;
  }
}

const preMv4 = new Array(4);
function getQ4Wasm(cx) {
  let q = cx.qCache[4];
  if (q) return q;
  wasmEx.resetP4();
  const preSt0 = new Uint8Array(memBuf, OFF_PREST, 20);
  let n = 0;
  for (let vi = 0; vi < 6; vi++) {
    preSt0.set(cx.views[vi].cc);
    n = wasmEx.runScanPre4(vi);
  }
  const p4M = _p4Meta.arr, p4C = _p4Coord.arr, p4P = _p4Pr.arr, p4Co = _p4Co.arr;
  // Bucket by (pr DESC, m3Idx ASC, vi ASC) -> natural PRE_C[4] order with 6-view interleaving!
  const M3_IDX = new Uint8Array([0,0,0,0,0,1,2,0,3,0,0,0,4,0,5,6,0,7]);
  const bCnt = new Int32Array(480); // 10 pr * 8 m3 * 6 vi
  for (let i = 0; i < n; i++) {
    const pk = p4M[i];
    const m3i = M3_IDX[(pk >>> 15) & 31];
    bCnt[p4P[i] * 48 + m3i * 6 + (pk >>> 20)]++;
  }
  const bOff = new Int32Array(480);
  const bCur = new Int32Array(480);
  let off = 0;
  for (let b = 0; b < 480; b++) { bOff[b] = off; bCur[b] = off; off += bCnt[b]; }
  const tmpIdx = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const pk = p4M[i];
    const b = p4P[i] * 48 + M3_IDX[(pk >>> 15) & 31] * 6 + (pk >>> 20);
    tmpIdx[bCur[b]++] = i;
  }
  const sMeta = new Int32Array(n);
  const sCoord = new Int32Array(n);
  const sPr = new Uint8Array(n);
  const sCo = new Uint16Array(n);
  let dst = 0;
  for (let p = 9; p >= 0; p--) {
    for (let m3i = 0; m3i < 8; m3i++) {
      const base = p * 48 + m3i * 6;
      const pos = [bOff[base], bOff[base+1], bOff[base+2], bOff[base+3], bOff[base+4], bOff[base+5]];
      const end = [pos[0]+bCnt[base], pos[1]+bCnt[base+1], pos[2]+bCnt[base+2], pos[3]+bCnt[base+3], pos[4]+bCnt[base+4], pos[5]+bCnt[base+5]];
      let active = true;
      while (active) {
        active = false;
        for (let vi = 0; vi < 6; vi++) {
          if (pos[vi] < end[vi]) {
            const src = tmpIdx[pos[vi]++];
            sMeta[dst] = p4M[src];
            sCoord[dst] = p4C[src];
            sPr[dst] = p;
            sCo[dst] = p4Co[src];
            dst++;
            active = true;
          }
        }
      }
    }
  }
  q = { n, meta: sMeta, coord: sCoord, pr: sPr, co: sCo };
  cx.qCache[4] = q;
  return q;
}

function runPl4(cx, targetD1, d2Cap, sL, budget) {
  if (cx.bestLen <= sL || budget <= 0) return;
  const cur = cx.cursor[4];
  if (cur[0] > targetD1) return;
  curCube = cx;
  curPl = 4;
  curPreMv = preMv4;
  stopLen = sL;
  maxD2Allowed = d2Cap;
  curLim = cost + budget;
  const q = getQ4Wasm(cx);
  const { n, meta, coord, pr: prA, co: coA } = q;

  for (let d1 = cur[0]; d1 <= targetD1 && cx.bestLen > sL && cx.bestLen > d1 + 4 && cost < curLim; d1++) {
    curD1 = d1;
    const startI = d1 === cur[0] ? cur[1] : 0;
    let completed = true;
    for (let i = startI; i < n; i++) {
      if (prA[i] > d1) continue;
      if (cx.bestLen <= sL || cx.bestLen <= d1 + 4 || cost >= curLim) {
        cur[0] = d1;
        cur[1] = i;
        completed = false;
        break;
      }
      const pk = meta[i];
      const m0 = pk & 31, m1 = (pk >>> 5) & 31, m2 = (pk >>> 10) & 31, m3 = (pk >>> 15) & 31, vi = pk >>> 20;
      const cd = coord[i];
      const cl = cd & 0xffff, tw = (cd >>> 16) & 0xfff, sy = cd >>> 28;
      const v = cx.views[vi];
      curAx = v.ax;
      curInv = v.isInv;
      mlLeft(M[m0], v.cc, tmp5A);
      mlLeft(M[m1], tmp5A, tmp5B);
      mlLeft(M[m2], tmp5B, tmp5A);
      mlLeft(M[m3], tmp5A, edgeStack[0]);
      cpStack[0] = perm8ToIdx(edgeStack[0], 0);
      ussStack[0] = gUSS(edgeStack[0]);
      coStack[0] = coA[i];
      preMv4[0] = m3; preMv4[1] = m2; preMv4[2] = m1; preMv4[3] = m0;
      validCP = 0;
      validEdge = 0;
      dfsP1(cl, tw, sy, d1, 6);
      if (cost >= curLim) {
        cur[0] = d1;
        cur[1] = i + 1;
        completed = false;
        break;
      }
    }
    if (completed) {
      cur[0] = d1 + 1;
      cur[1] = 0;
    }
  }
}

function getQ(cx, pl) {
  let q = cx.qCache[pl];
  if (q) return q;
  q = [];
  const pcs = PRE_C[pl];
  const maxKeepPr = 9;
  for (let pi = 0; pi < pcs.length; pi++) {
    const pc = pcs[pi];
    for (let vi = 0; vi < 6; vi++) {
      const v = cx.views[vi];
      const cc = pl ? ml(pc, v.cc, tmpB) : v.cc;
      const r0 = R2[gS(cc) * E + gF(cc)] - 16;
      const cl = r0 >>> 4;
      const sy = r0 & 15;
      const co = gT(cc);
      const tw = tC[co * 16 + sy];
      const pr = gp(cl * T + tw);
      if (pr <= maxKeepPr) q.push(pl === 4 ? [vi, pi, cl, tw, sy, pr, -1, -1, co] : [vi, pi, cl, tw, sy, pr, perm8ToIdx(cc, 0), gUSS(cc), co]);
    }
  }
  q.sort((a, b) => b[5] - a[5]);
  cx.qCache[pl] = q;
  return q;
}

function getQ0Exp(cx) {
  if (cx.q0Exp) return cx.q0Exp;
  const q = [];
  for (let vi = 0; vi < 6; vi++) {
    const v = cx.views[vi];
    for (let m = 0; m < 18; m++) {
      const cc = ml(v.cc, M[m], tmpB);
      const r0 = R2[gS(cc) * E + gF(cc)] - 16;
      const cl = r0 >>> 4;
      const sy = r0 & 15;
      const co = gT(cc);
      const tw = tC[co * 16 + sy];
      const pr = gp(cl * T + tw);
      q.push([vi, m, cl, tw, sy, pr, perm8ToIdx(cc, 0), gUSS(cc), co]);
    }
  }
  // Sort by pr ascending so cheapest/closest branches are searched first? No, test exact pr<=d1-1 naturally
  q.sort((a, b) => a[5] - b[5]);
  cx.q0Exp = q;
  return q;
}

// Fine-grained resumable pl=0 search for d1 >= 12 (108 depth-1 units, ~0.18M each — ZERO skipped views!)
function runPl0Deep(cx, targetD1, d2Cap, sL, budget) {
  if (cx.bestLen <= sL || budget <= 0) return;
  const cur = cx.cursor0Exp;
  if (cur[0] > targetD1) return;
  curCube = cx;
  curPl = 0;
  stopLen = sL;
  maxD2Allowed = d2Cap;
  curLim = cost + budget;
  const q = getQ0Exp(cx);

  for (let d1 = cur[0]; d1 <= targetD1 && cx.bestLen > sL && cx.bestLen > d1 && cost < curLim; d1++) {
    const subD1 = d1 - 1;
    curD1 = d1;
    const startI = d1 === cur[0] ? cur[1] : 0;
    let completed = true;
    for (let i = startI; i < q.length; i++) {
      const x = q[i];
      if (x[5] > subD1) continue;
      if (cx.bestLen <= sL || cx.bestLen <= d1 || cost >= curLim) {
        cur[0] = d1;
        cur[1] = i;
        completed = false;
        break;
      }
      const v = cx.views[x[0]];
      const m0 = x[1];
      curAx = v.ax;
      curInv = v.isInv;
      curPreMv = PRE_MV[0][0];
      p1Path[0] = m0;
      cpStack[0] = perm8ToIdx(v.cc, 0);
      ussStack[0] = gUSS(v.cc);
      coStack[0] = gT(v.cc);
      cpStack[1] = x[6];
      ussStack[1] = x[7];
      coStack[1] = x[8];
      edgeStack[0].set(v.cc);
      mlEdges(v.cc, M[m0], edgeStack[1]);
      // Run WASM dfsP1 starting at depth 1 (rm = d1 - 1, lf = (m0/3)|0)!
      const lim10 = Math.min(2_100_000_000, Math.floor(curLim * 10));
      const cost10 = Math.floor(cost * 10);
      const newCost10 = wasmEx.runDfsP1From1(x[2], x[3], x[4], d1, (m0 / 3) | 0, curCube.bestLen, stopLen, maxD2Allowed, lim10, cost10);
      cost = newCost10 / 10;
      if (cost >= curLim) {
        // Fine-grained unit (~0.18M): only mark i+1 if completed, otherwise retry i next slice only if budget was tiny
        cur[0] = d1;
        cur[1] = i + 1;
        completed = false;
        break;
      }
    }
    if (completed) {
      cur[0] = d1 + 1;
      cur[1] = 0;
    }
  }
}

function runSlice(cx, pl, targetD1, d2Cap, sL, budget) {
  if (cx.bestLen <= sL || budget <= 0) return;
  const cur = cx.cursor[pl];
  if (cur[0] > targetD1) return;
  curCube = cx;
  curPl = pl;
  stopLen = sL;
  maxD2Allowed = d2Cap;
  curLim = cost + budget;
  const q = getQ(cx, pl);

  for (let d1 = cur[0]; d1 <= targetD1 && cx.bestLen > sL && cx.bestLen > d1 + pl && cost < curLim; d1++) {
    curD1 = d1;
    const startI = d1 === cur[0] ? cur[1] : 0;
    let completed = true;
    for (let i = startI; i < q.length; i++) {
      const x = q[i];
      if (x[5] > d1) continue;
      if (cx.bestLen <= sL || cx.bestLen <= d1 + pl || cost >= curLim) {
        cur[0] = d1;
        cur[1] = i;
        completed = false;
        break;
      }
      const v = cx.views[x[0]];
      curAx = v.ax;
      curInv = v.isInv;
      curPreMv = PRE_MV[pl][x[1]];
      if (pl) mlEdges(PRE_C[pl][x[1]], v.cc, edgeStack[0]);
      else edgeStack[0].set(v.cc);
      if (x[6] < 0) {
        const cc4 = ml(PRE_C[4][x[1]], v.cc, tmpB);
        x[6] = perm8ToIdx(cc4, 0);
        x[7] = gUSS(cc4);
      }
      cpStack[0] = x[6];
      ussStack[0] = x[7];
      coStack[0] = x[8];
      validCP = 0;
      validEdge = 0;
      dfsP1(x[2], x[3], x[4], d1, 6);
      if (cost >= curLim) {
        cur[0] = d1;
        cur[1] = i + 1;
        completed = false;
        break;
      }
    }
    if (completed) {
      cur[0] = d1 + 1;
      cur[1] = 0;
    }
  }
}

// === Multi-Stage Schedule ===
const TOTAL_BUDGET = Number(env.MAKEFUN_CAP || 62_000_000);

for (const [pl, maxD1, d2Cap, frac] of [
  [0, 10, 12, 0.02],
  [1, 9,  11, 0.02],
  [2, 8,  11, 0.02],
  [3, 7,  11, 0.02],
  [3, 8,  10, 0.02],
  [2, 9,  10, 0.02],
  [1, 10, 10, 0.02],
  [0, 11, 10, 0.02],
]) {
  for (const cx of cubes) {
    if (cost >= TOTAL_BUDGET) break;
    runSlice(cx, pl, maxD1, d2Cap, 15, Math.floor(TOTAL_BUDGET * frac));
  }
}

const SLICES = [
  // 1) Fast K=12 on >= 19, 18, 17
  [19, 0, 12, 10, 17, 0.02, 15],
  [19, 1, 11, 10, 17, 0.02, 15],
  [19, 2, 10, 10, 17, 0.02, 15],
  [19, 3, 9,  10, 17, 0.02, 15],
  [19, 4, 8,  10, 17, 0.02, 15],
  [19, 5, 7,  10, 17, 0.03, 15],
  [18, 0, 12, 10, 17, 0.02, 15],
  [18, 1, 11, 10, 17, 0.02, 15],
  [18, 2, 10, 10, 17, 0.02, 15],
  [18, 3, 9,  10, 17, 0.02, 15],
  [18, 4, 8,  10, 17, 0.02, 15],
  [18, 5, 7,  10, 17, 0.03, 15],
  [17, 0, 12, 10, 16, 0.02, 15],
  [17, 1, 11, 10, 16, 0.02, 15],
  [17, 2, 10, 10, 16, 0.02, 15],
  [17, 3, 9,  10, 16, 0.02, 15],
  [17, 4, 8,  10, 16, 0.02, 15],
  [17, 5, 7,  10, 16, 0.015, 15],
  // 2) Crush ALL >= 19 completely (K=13 then K=14!)
  [19, 0, 13, 9,  18, 0.05, 15],
  [19, 1, 12, 9,  18, 0.04, 15],
  [19, 2, 11, 9,  18, 0.04, 15],
  [19, 3, 10, 9,  18, 0.04, 15],
  [19, 4, 9,  9,  18, 0.03, 15],
  [19, 5, 8,  9,  18, 0.04, 15],
  [19, 0, 14, 8,  18, 0.38, 15],
  [19, 1, 13, 8,  18, 0.20, 15],
  // 3) FAST pl=6 (max 2 views = ~2.2M) ONLY on hc0 <= 8 stubborn 18-move cubes!
  [18, 6, 7,  8,  17, 0.044, 8],
  // 4) ALL 18 -> 17 K=13 (full pl=0..5)
  [18, 0, 13, 9,  17, 0.030, 15],
  [18, 1, 12, 9,  17, 0.030, 15],
  [18, 2, 11, 9,  17, 0.030, 15],
  [18, 3, 10, 9,  17, 0.026, 15],
  [18, 4, 9,  9,  17, 0.034, 15],
  [18, 5, 8,  9,  17, 0.026, 15],
  // 5) ALL 17 -> 16 K=13 (cheap +4.7k/step!)
  [17, 0, 13, 9,  16, 0.028, 15],
  [17, 1, 12, 9,  16, 0.028, 15],
  [17, 2, 11, 9,  16, 0.028, 15],
  [17, 3, 10, 9,  16, 0.024, 15],
  [17, 4, 9,  9,  16, 0.024, 15],
  [17, 5, 8,  9,  16, 0.018, 15],
  // 5.5) Finish remaining pl=6 views (vi=2..5) on stubborn hc0 <= 8 18-move cubes!
  [18, 6, 7,  8,  17, 0.088, 8],
  // 6) PRECISION K=14 Round-Robin on hc0 <= 8 18-move cubes FIRST!
  [18, 0, 14, 8,  17, 0.14,  8],
  [18, 1, 13, 8,  17, 0.14,  8],
  [18, 0, 14, 8,  17, 0.22,  8],
  [18, 1, 13, 8,  17, 0.20,  8],
  [18, 2, 12, 8,  17, 0.14,  8],
  // 7) Remaining K=14 on ALL 18 -> 17 then 17 -> 16 (sorted by hc0 asc, minP asc)
  [18, 0, 14, 8,  17, 0.18,  15],
  [18, 1, 13, 8,  17, 0.16,  15],
  [18, 2, 12, 8,  17, 0.14,  15],
  [18, 3, 11, 8,  17, 0.12,  15],
  [17, 0, 14, 8,  16, 0.20,  15],
  [17, 1, 13, 8,  16, 0.18,  15],
  [17, 2, 12, 8,  16, 0.15,  15],
  // 8) Tiny cheap floor on 16 -> 15
  [16, 0, 12, 8,  15, 0.02,  15],
  [16, 1, 11, 8,  15, 0.02,  15],
  [16, 2, 10, 8,  15, 0.02,  15],
];

for (const [minL, pl, d1Max, d2Cap, sL, frac, maxHc] of SLICES) {
  if (cost >= TOTAL_BUDGET) break;
  const targets = cubes.filter((c) => c.bestLen >= minL && c.hc0 <= maxHc);
  if (!targets.length) continue;
  targets.sort((a, b) => (b.bestLen - a.bestLen) || (a.hc0 - b.hc0) || (a.minP - b.minP));
  const rem = TOTAL_BUDGET - cost;
  const perCube = Math.min(Math.floor(rem / targets.length), Math.floor(TOTAL_BUDGET * frac));
  if (pl + d1Max >= 14) { for (const c of cubes) { c.qCache[4] = null; c.q5Cache = null; } }
  for (const cx of targets) {
    if (cost >= TOTAL_BUDGET) break;
    if (pl === 5) runPl5(cx, d1Max, d2Cap, sL, perCube);
    else if (pl === 4) runPl4(cx, d1Max, d2Cap, sL, perCube);
    else if (pl === 6) runPl6(cx, d2Cap, sL, perCube);
    else if (pl === 0 && d1Max >= 12) runPl0Deep(cx, d1Max, d2Cap, sL, perCube);
    else runSlice(cx, pl, d1Max, d2Cap, sL, perCube);
  }
}

// === Output ===
for (const cx of cubes) {
  const dir = OD + '/' + cx.id;
  fs.mkdirSync(dir, { recursive: true });
  const str = cx.bestMoves.map((m) => F[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
  fs.writeFileSync(dir + '/solution.txt', str + '\n');
}

if (PROFILE) {
  const tEnd = performance.now();
  console.error(
    JSON.stringify({
      p1_ms: Math.round(tP1 - tStart),
      p2_ms: Math.round(tP2 - tP1),
      hc_ms: Math.round(tHc1 - tHc0),
      search_ms: Math.round(tEnd - tP2),
      total_ms: Math.round(tEnd - tStart),
      nInner: wasmEx.getStats(0),
      nRm1: wasmEx.getStats(1),
      nLeaf: wasmEx.getStats(2),
      nLeafPass: wasmEx.getStats(3),
      nP2: wasmEx.getStats(4),
      nPre5,
      cost: Math.round(cost),
      lens: cubes.map((c) => c.bestLen),
    })
  );
}
