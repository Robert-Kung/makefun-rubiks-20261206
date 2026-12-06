import * as fs from 'node:fs';
import { performance } from 'node:perf_hooks';

const PROFILE = process.env.MAKEFUN_PROFILE === '1';
const tStart = PROFILE ? performance.now() : 0;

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
const sm = U32(4096);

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
const sUTab = U8(256);
for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) sUTab[(a << 4) | b] = sU(a, b);

const sM = U8(16 * 18);
const tC = U16(T * 16);
const tM = U16(T * 18);
const R2 = U32(S * E);
const nC = 64430;
const fS = U32(nC * 18);
const P = U8((nC * T + 1) >> 1);
// 1-bit bitmap for d <= 8 (17.6 MB = 4x smaller L3/dTLB footprint for r1===8!)
const B8 = U8((nC * T + 7) >> 3);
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

  const cj = (c, s) => {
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
  const sY = U16(nC);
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
  let q0 = U32(1_000_000);
  let q1 = U32(1_000_000);
  let ql = 1;
  q0[0] = 0;

  for (let d = 0; d < 7; d++) {
    const nd = d + 1;
    const xorVal = 9 ^ nd;
    let nl = 0;
    for (let i = 0; i < ql; i++) {
      const u = q0[i];
      const cl = (u / T) | 0;
      const tw = u - cl * T;
      const oF = cl * 18;
      const oT = tw * 18;
      for (let m = 0; m < 18; m++) {
        const r = fS[oF + m];
        const c2 = r >>> 4;
        const t2 = tC[tM[oT + m] * 16 + (r & 15)];
        const x0 = c2 * T + t2;
        if (((P[x0 >> 1] >> ((x0 & 1) << 2)) & 15) === 9) {
          P[x0 >> 1] ^= xorVal << ((x0 & 1) << 2);
          B8[x0 >>> 3] |= 1 << (x0 & 7);
          if (nd < 7) q1[nl++] = x0;
          const symMask = sY[c2];
          if (symMask > 1) {
            for (let s = 1; s < 16; s++) {
              if (symMask & (1 << s)) {
                const xs = c2 * T + tC[t2 * 16 + s];
                if (((P[xs >> 1] >> ((xs & 1) << 2)) & 15) === 9) {
                  P[xs >> 1] ^= xorVal << ((xs & 1) << 2);
                  B8[xs >>> 3] |= 1 << (xs & 7);
                  if (nd < 7) q1[nl++] = xs;
                }
              }
            }
          }
        }
      }
    }
    const tmp = q0;
    q0 = q1;
    q1 = tmp;
    ql = nl;
  }

  const totalStates = nC * T;
  const xor8 = 9 ^ 8;
  for (let u = 0; u < totalStates; u++) {
    if (((P[u >> 1] >> ((u & 1) << 2)) & 15) !== 7) continue;
    const cl = (u / T) | 0;
    const tw = u - cl * T;
    const oF = cl * 18;
    const oT = tw * 18;
    for (let m = 0; m < 18; m++) {
      const r = fS[oF + m];
      const c2 = r >>> 4;
      const t2 = tC[tM[oT + m] * 16 + (r & 15)];
      const x0 = c2 * T + t2;
      if (((P[x0 >> 1] >> ((x0 & 1) << 2)) & 15) === 9) {
        P[x0 >> 1] ^= xor8 << ((x0 & 1) << 2);
        B8[x0 >>> 3] |= 1 << (x0 & 7);
        const symMask = sY[c2];
        if (symMask > 1) {
          for (let s = 1; s < 16; s++) {
            if (symMask & (1 << s)) {
              const xs = c2 * T + tC[t2 * 16 + s];
              if (((P[xs >> 1] >> ((xs & 1) << 2)) & 15) === 9) {
                P[xs >> 1] ^= xor8 << ((xs & 1) << 2);
                B8[xs >>> 3] |= 1 << (xs & 7);
              }
            }
          }
        }
      }
    }
  }
}

const tP1 = PROFILE ? performance.now() : 0;

// === Phase-2 Move Tables, G0 cpMove18/ussMove18, & Exact Pruning Tables ===
const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const P2_FACE = P2_MOVES.map((m) => (m / 3) | 0);
const cpMove18 = U16(FACT8 * 18);
const ussMove18 = U16(USS_N * 18);
const cpMove = U16(FACT8 * 10);
const epMove = U16(FACT8 * 10);
const spMove = U8(FACT4 * 10);
const cpSpPrun = U8(FACT8 * FACT4);
const epSpPrun = U8(FACT8 * FACT4);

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

// === PRE[0..4] + Input Parsing ===
const MAX_PL = 4;
const PRE_MV = [[[]]];
const PRE_C = [[ID0]];
for (let d = 1; d <= MAX_PL; d++) {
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
    cubes.push({
      id,
      views,
      bestLen: 99,
      bestMoves: null,
      qCache: new Array(MAX_PL + 1),
      cursor: Array.from({ length: MAX_PL + 1 }, () => [0, 0]),
    });
  }
}

// === Search Engine (B8 bitmap + sUTab + r1<=8 guard + tM-first rm=1) ===
const invMove = (m) => m + 2 - (m % 3) * 2;
const p1Path = U8(20);
const p2Path = U8(20);
const cpStack = U16(18);
const ussStack = U16(18);
const edgeStack = Array.from({ length: 18 }, () => U8(20));
const tmpB = U8(20);
let validCP = 0;
let validEdge = 0;

const NM1 = [];
for (let lf = 0; lf <= 6; lf++) {
  const arr = [];
  for (let g = 0; g < 6; g++) {
    if (lf < 6 && (g === lf || g === lf - 3)) continue;
    arr.push(g * 3, g * 3 + 1, g * 3 + 2);
  }
  NM1.push(U8(arr.length));
  NM1[lf].set(arr);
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
let cost = 0;
const W_RM1 = 0.5;
const W_LEAF = 0.6;
const W_LEAF_PASS = 2.5;
const W_P2 = 0.4;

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

function dfsP2(cp, ep, sp, rem, lf, dp) {
  nP2++;
  cost += W_P2;
  if (rem === 0) return cp === 0 && ep === 0 && sp === 0;
  const oC = cp * 10;
  const oE = ep * 10;
  const oS = sp * 10;
  const r1 = rem - 1;
  const moves = NM2[lf];
  const len = moves.length;
  for (let i = 0; i < len; i++) {
    const k = moves[i];
    const cp2 = cpMove[oC + k];
    const sp2 = spMove[oS + k];
    if (cpSpPrun[cp2 * FACT4 + sp2] > r1) continue;
    const ep2 = epMove[oE + k];
    if (epSpPrun[ep2 * FACT4 + sp2] > r1) continue;
    p2Path[dp] = k;
    if (r1 === 0) {
      if (cp2 === 0 && ep2 === 0 && sp2 === 0) return true;
    } else if (dfsP2(cp2, ep2, sp2, r1, P2_FACE[k], dp + 1)) {
      return true;
    }
    if (cost >= curLim) return false;
  }
  return false;
}

function checkLeaf(lf) {
  nLeaf++;
  cost += W_LEAF;
  const maxD2 = Math.min(maxD2Allowed, curCube.bestLen - 1 - curD1 - curPl);
  if (maxD2 < 0) return;

  let cp = cpStack[validCP];
  let uss = ussStack[validCP];
  for (let i = validCP; i < curD1; i++) {
    const m = p1Path[i];
    cp = cpMove18[cp * 18 + m];
    uss = ussMove18[uss * 18 + m];
    cpStack[i + 1] = cp;
    ussStack[i + 1] = uss;
  }
  validCP = curD1;

  const sp = uss;
  const h1 = cpSpPrun[cp * FACT4 + sp];
  if (h1 > maxD2) return;

  nLeafPass++;
  cost += W_LEAF_PASS;
  for (let i = validEdge; i < curD1; i++) {
    mlEdges(edgeStack[i], M[p1Path[i]], edgeStack[i + 1]);
  }
  validEdge = curD1;
  const ep = perm8ToIdx(edgeStack[curD1], 8);
  const h2 = epSpPrun[ep * FACT4 + sp];
  const h0 = h1 > h2 ? h1 : h2;
  if (h0 > maxD2) return;
  if (h0 === 0) {
    if (cp === 0 && ep === 0 && sp === 0) recordSolution(curD1, 0);
    return;
  }
  for (let d2 = h0; d2 <= maxD2 && curD1 + curPl + d2 < curCube.bestLen && cost < curLim; d2++) {
    if (dfsP2(cp, ep, sp, d2, lf, 0)) {
      recordSolution(curD1, d2);
      return;
    }
  }
}

function dfsP1(cl, tw, sy, rm, lf) {
  if (rm === 0) {
    checkLeaf(lf);
    return;
  }
  const oF = cl * 18;
  const oT = tw * 18;
  const oS = sy * 18;
  const moves = NM1[lf];
  const len = moves.length;
  const dp = curD1 - rm;

  if (rm === 1) {
    nRm1++;
    cost += W_RM1;
    for (let i = 0; i < len; i++) {
      const m = moves[i];
      const mc = sM[oS + m];
      if (tM[oT + mc] === 0 && fS[oF + mc] < 16) {
        if (validCP > dp) validCP = dp;
        if (validEdge > dp) validEdge = dp;
        p1Path[dp] = m;
        checkLeaf((m / 3) | 0);
        if (curCube.bestLen <= stopLen || curCube.bestLen <= curD1 + curPl || cost >= curLim) return;
      }
    }
    return;
  }

  nInner++;
  cost += 1;
  if (cost >= curLim) return;
  const r1 = rm - 1;
  for (let i = 0; i < len; i++) {
    const m = moves[i];
    const mc = sM[oS + m];
    const r = fS[oF + mc];
    const c2 = r >>> 4;
    const s2 = r & 15;
    const t2 = tC[tM[oT + mc] * 16 + s2];
    const x = c2 * T + t2;
    if (x === 0) continue;
    if (r1 === 8) {
      if ((B8[x >>> 3] & (1 << (x & 7))) === 0) continue;
    } else if (r1 < 8) {
      if (((P[x >> 1] >> ((x & 1) << 2)) & 15) > r1) continue;
    }
    if (validCP > dp) validCP = dp;
    if (validEdge > dp) validEdge = dp;
    p1Path[dp] = m;
    dfsP1(c2, t2, sUTab[(s2 << 4) | sy], r1, (m / 3) | 0);
    if (curCube.bestLen <= stopLen || curCube.bestLen <= curD1 + curPl || cost >= curLim) return;
  }
}

function getQ(cx, pl) {
  let q = cx.qCache[pl];
  if (q) return q;
  q = [];
  const pcs = PRE_C[pl];
  const maxKeepPr = pl === 4 ? 8 : 9;
  for (let pi = 0; pi < pcs.length; pi++) {
    const pc = pcs[pi];
    for (let vi = 0; vi < 6; vi++) {
      const v = cx.views[vi];
      const cc = pl ? ml(pc, v.cc, tmpB) : v.cc;
      const r0 = R2[gS(cc) * E + gF(cc)] - 16;
      const cl = r0 >>> 4;
      const sy = r0 & 15;
      const tw = tC[gT(cc) * 16 + sy];
      const pr = gp(cl * T + tw);
      if (pr <= maxKeepPr) q.push([vi, pi, cl, tw, sy, pr, perm8ToIdx(cc, 0), gUSS(cc)]);
    }
  }
  q.sort((a, b) => b[5] - a[5]);
  cx.qCache[pl] = q;
  return q;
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
      cpStack[0] = x[6];
      ussStack[0] = x[7];
      if (pl) mlEdges(PRE_C[pl][x[1]], v.cc, edgeStack[0]);
      else edgeStack[0].set(v.cc);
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
const TOTAL_BUDGET = Number(env.MAKEFUN_CAP || 30_000_000);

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
  // Tier 1: Crush >= 19 FIRST!
  [19, 4, 8,  10, 17, 0.08],
  [19, 3, 9,  10, 17, 0.08],
  [19, 2, 10, 10, 17, 0.06],
  [19, 1, 11, 10, 17, 0.05],
  [19, 0, 12, 10, 17, 0.04],
  [19, 4, 9,  9,  18, 0.14],
  [19, 3, 10, 9,  18, 0.14],
  [19, 2, 11, 9,  18, 0.10],
  [19, 1, 12, 9,  18, 0.08],
  // Tier 2: Attack 18 -> 17
  [18, 4, 8,  10, 16, 0.07],
  [18, 3, 9,  10, 16, 0.07],
  [18, 2, 10, 10, 16, 0.06],
  [18, 1, 11, 10, 16, 0.04],
  [18, 4, 9,  9,  17, 0.14],
  [18, 3, 10, 9,  17, 0.14],
  [18, 2, 11, 9,  17, 0.10],
  // Tier 3: Attack 17 -> 16
  [17, 4, 8,  10, 15, 0.07],
  [17, 3, 9,  10, 15, 0.07],
  [17, 2, 10, 10, 15, 0.06],
  [17, 4, 9,  9,  16, 0.18],
  [17, 3, 10, 9,  16, 0.18],
  [17, 2, 11, 9,  16, 0.14],
  // Tier 4: Leftover budget on 16 -> 15
  [16, 4, 8,  9,  15, 0.20],
  [16, 3, 9,  9,  15, 0.20],
  [16, 2, 10, 9,  15, 0.20],
  [16, 4, 9,  9,  15, 0.40],
  [16, 3, 10, 9,  15, 0.40],
];

for (const [minL, pl, maxD1, d2Cap, sL, frac] of SLICES) {
  if (cost >= TOTAL_BUDGET) break;
  const targets = cubes.filter((c) => c.bestLen >= minL);
  if (!targets.length) continue;
  targets.sort((a, b) => b.bestLen - a.bestLen);
  const rem = TOTAL_BUDGET - cost;
  const perCube = Math.min(Math.floor(rem / targets.length), Math.floor(TOTAL_BUDGET * frac));
  for (const cx of targets) {
    if (cost >= TOTAL_BUDGET) break;
    runSlice(cx, pl, maxD1, d2Cap, sL, perCube);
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
      search_ms: Math.round(tEnd - tP2),
      total_ms: Math.round(tEnd - tStart),
      nInner,
      nRm1,
      nLeaf,
      nLeafPass,
      nP2,
      cost: Math.round(cost),
      lens: cubes.map((c) => c.bestLen),
    })
  );
}
