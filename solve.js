// diff-speed-01: a faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// Same answers, byte for byte. The search is Myers's greedy search with make.fun's
// own rule (the common prefix, then the common suffix, then the greedy search that
// keeps on each diagonal the path reaching furthest into the old text, and takes the
// deletion when a deletion and an insertion reach the same point; no edge pruning;
// every run of equal lines followed as far as it goes), run on integer line ids in
// typed arrays with no allocation in the search loop. The patch is built the way
// makefun-diff builds it (header, hunks with 3 lines of context, deletions before
// insertions, "%" after a line with no newline).
//
// Why it is faster: makefun-diff (from jsdiff) allocates a path object and a linked
// component per search step, and rebuilds every line as a new string; here the lines
// are the split parts themselves, hashed once to small integers, and the search keeps
// only one integer per diagonal per edit distance (the V trace), which the backtrack
// then reads to rebuild the same script.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** Run kinds, as small integers (the patch writes them as =, -, +). */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/**
 * A text's lines: the parts `text.split('\n')` gives, the line count, and whether
 * the last line ends without a newline. Line i is parts[i]; it carries a "\n"
 * unless it is the last line and `bare` is true. This matches makefun-diff's
 * tokenize exactly (the empty text has no lines; "\n" has one, an empty line).
 */
function tokenize(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const bare = parts[last] !== '';
  return { parts, n: bare ? parts.length : parts.length - 1, bare };
}

/**
 * The edit script of the middle slices (integer line ids), as runs [kind, count]
 * in order: Myers's greedy search, V trace kept for the backtrack, the same
 * decisions makefun-diff's editRuns makes, step for step.
 */
function editRuns(a2, b2, n2, m2) {
  // No middle, or one side empty: the search has nothing to do (or only
  // deletions / insertions, which merge into one run, as jsdiff's addToPath does).
  if (n2 === 0 && m2 === 0) return [];
  if (n2 === 0) return [[INSERT, m2]];
  if (m2 === 0) return [[DELETE, n2]];

  // Vs[d] is the V array at edit distance d: Vs[d][k + d] stores x + 1, where x
  // is the old lines consumed after the snake on diagonal k, and 0 where the
  // diagonal is dead. The +1 means a fresh (zero-filled) array needs no fill.
  const Vs = [];
  let x = 0;
  let y = 0;
  while (x < n2 && y < m2 && a2[x] === b2[y]) {
    x++;
    y++;
  }
  Vs.push(new Int32Array([x + 1]));
  let D = x === n2 && y === m2 ? 0 : -1;
  for (let d = 1; D < 0 && d <= n2 + m2; d++) {
    const Vd = new Int32Array(2 * d + 1);
    const prev = Vs[d - 1];
    // k = -d: only the insertion predecessor (diagonal k+1) can exist.
    {
      const k = -d;
      const ip = prev[0];
      if (ip !== 0 && ip - k <= m2 + 1) {
        let xx = ip - 1;
        let yy = xx - k;
        while (xx < n2 && yy < m2 && a2[xx] === b2[yy]) {
          xx++;
          yy++;
        }
        Vd[0] = xx + 1;
        if (xx === n2 && yy === m2) D = d;
      }
    }
    // Interior k: both predecessors exist.
    if (D < 0) {
      for (let k = -d + 2; k <= d - 2; k += 2) {
        const idx = k + d;
        const dp = prev[idx - 2];
        const ip = prev[idx];
        let xDel = -1;
        let xIns = -1;
        if (dp !== 0 && dp <= n2) xDel = dp; // dp is x' + 1, and xDel is x' + 1
        if (ip !== 0 && ip - k <= m2 + 1) xIns = ip - 1;
        if (xDel < 0 && xIns < 0) continue; // neither move is a candidate here
        // The candidate further into the old text, and the deletion on a tie.
        let xx = xDel >= xIns ? xDel : xIns;
        let yy = xx - k;
        while (xx < n2 && yy < m2 && a2[xx] === b2[yy]) {
          xx++;
          yy++;
        }
        Vd[idx] = xx + 1;
        if (xx === n2 && yy === m2) {
          D = d;
          break;
        }
      }
    }
    // k = d: only the deletion predecessor (diagonal k-1) can exist.
    if (D < 0) {
      const k = d;
      const dp = prev[2 * d - 2];
      if (dp !== 0 && dp <= n2) {
        let xx = dp;
        let yy = xx - k;
        while (xx < n2 && yy < m2 && a2[xx] === b2[yy]) {
          xx++;
          yy++;
        }
        Vd[2 * d] = xx + 1;
        if (xx === n2 && yy === m2) D = d;
      }
    }
    Vs.push(Vd);
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack from (D, k = n2 - m2, x = n2, y = m2), re-applying the same
  // candidate rule at each step, so the path is the search's own first path.
  const rev = [];
  let xx = n2;
  let yy = m2;
  let kk = n2 - m2;
  for (let d = D; d >= 1; d--) {
    const prev = Vs[d - 1];
    const prevLen = prev.length;
    const di = kk + d - 2;
    const ii = kk + d;
    let xDel = -1;
    let xIns = -1;
    let delPrev = -1;
    let insPrev = -1;
    if (di >= 0 && di < prevLen) {
      const dp = prev[di];
      if (dp !== 0 && dp <= n2) {
        delPrev = dp - 1;
        xDel = dp;
      }
    }
    if (ii >= 0 && ii < prevLen) {
      const ip = prev[ii];
      if (ip !== 0 && ip - kk <= m2 + 1) {
        insPrev = ip - 1;
        xIns = ip - 1;
      }
    }
    if (xDel < 0 && xIns < 0) throw new Error('makefun-diff: the backtrack found no predecessor');
    if (xDel >= xIns) {
      // Deletion: the snake after it, then the deleted old line delPrev.
      const snake = xx - xDel;
      if (snake > 0) rev.push([KEEP, snake]);
      rev.push([DELETE, 1]);
      xx = delPrev;
      yy = delPrev - (kk - 1);
      kk = kk - 1;
    } else {
      // Insertion: the snake after it, then the inserted new line.
      const snake = xx - xIns;
      if (snake > 0) rev.push([KEEP, snake]);
      rev.push([INSERT, 1]);
      xx = insPrev;
      yy = insPrev - (kk + 1);
      kk = kk + 1;
    }
  }
  const s0 = Vs[0][0] - 1;
  if (s0 > 0) rev.push([KEEP, s0]);

  // Reverse into forward order, merging runs of one kind (as addToPath does).
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === r[0]) last[1] += r[1];
    else runs.push([r[0], r[1]]);
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new (the header). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  // Identical texts: the first line alone (the whole text is the common prefix).
  if (input.old === input.new) {
    const n = input.old === '' ? 0 : input.old.split('\n').length - (input.old.endsWith('\n') ? 1 : 0);
    return `${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }

  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.n;
  const m = b.n;

  // One integer id per distinct line, shared by both texts: newline lines in
  // one map, lines with no newline (only ever a text's last line) in another,
  // so a bare line never equals a line with a newline, and two bare lines with
  // the same text do. The keys are the split parts themselves: no line is
  // rebuilt as a new string.
  const idMap = new Map();
  const bareMap = new Map();
  let nextId = 0;
  const idsFor = (t) => {
    const ids = new Int32Array(t.n);
    for (let i = 0; i < t.n; i++) {
      const part = t.parts[i];
      if (t.bare && i === t.n - 1) {
        let id = bareMap.get(part);
        if (id === undefined) {
          id = nextId++;
          bareMap.set(part, id);
        }
        ids[i] = id;
      } else {
        let id = idMap.get(part);
        if (id === undefined) {
          id = nextId++;
          idMap.set(part, id);
        }
        ids[i] = id;
      }
    }
    return ids;
  };
  const aIds = idsFor(a);
  const bIds = idsFor(b);

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const n2 = n - prefix - suffix;
  const m2 = m - prefix - suffix;
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  const mid = editRuns(aIds.subarray(prefix, prefix + n2), bIds.subarray(prefix, prefix + m2), n2, m2);
  for (const r of mid) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === r[0]) last[1] += r[1];
    else runs.push(r);
  }
  if (suffix > 0) runs.push([KEEP, suffix]);

  // The change runs: each a stretch of deletions and insertions between two kept
  // lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r[0] === KEEP) {
      o += r[1];
      p += r[1];
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r[0] === DELETE) {
      c.dels += r[1];
      o += r[1];
      deleted += r[1];
    } else {
      c.ins += r[1];
      p += r[1];
      inserted += r[1];
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // The patch. A line is written with its op and a newline, and a line with no
  // newline is written with one and followed by a line "%". Kept and deleted
  // lines come from the old text, inserted lines from the new text.
  const aParts = a.parts;
  const bParts = b.parts;
  const aLast = n - 1;
  const bLast = m - 1;
  const aBare = a.bare;
  const bBare = b.bare;
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(aBare && at === aLast ? `=${aParts[at]}\n%\n` : `=${aParts[at]}\n`);
      for (let i = 0; i < c.dels; i++) {
        const j = c.o + i;
        out.push(aBare && j === aLast ? `-${aParts[j]}\n%\n` : `-${aParts[j]}\n`);
      }
      for (let i = 0; i < c.ins; i++) {
        const j = c.p + i;
        out.push(bBare && j === bLast ? `+${bParts[j]}\n%\n` : `+${bParts[j]}\n`);
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(aBare && at === aLast ? `=${aParts[at]}\n%\n` : `=${aParts[at]}\n`);
  }
  return out.join('');
}
