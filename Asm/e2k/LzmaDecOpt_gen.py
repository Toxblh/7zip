#!/usr/bin/env python3
# LzmaDecOpt_gen.py -- generator of Asm/e2k/LzmaDecOpt.s
# 2026-12-08 : Anton Palgunov : Public domain
# The hand-scheduled e2k (elbrus-v5) decoder of the runs of LZMA literals
# (LzmaDec_E2k_Run), 7-cycle bit step: normal and matched literals + IsMatch bit in asm,
# everything else through LzmaDec_E2k_Help() in C/LzmaDec.c.
# Usage: python3 LzmaDecOpt_gen.py > LzmaDecOpt.s
# Without arguments it produces the committed LzmaDecOpt.s. The key=value arguments
# (gap, stb, p7, ls, nodisp, bench, st1, keep, drop, subst, lazy) are scheduling and
# timing experiments only; the STALL lines on stderr report the latency check.
import sys, re

CH = {'any': (2,5,0,3,1,4), 'cmp': (0,3,1,4), 'ld': (0,3,2,5), 'st': (2,5), 'mul': (1,4)}
LAT = {'any': 1, 'cmp': 2, 'ld': 3, 'st': 0, 'mul': 4}
LAZY = 'lazy' in sys.argv
OPT = dict(a.split('=') for a in sys.argv[1:] if '=' in a)
GAP = [int(x) for x in OPT.get('gap', '').split(',') if x]      # insert an empty bundle before these core bundle indexes
NB = 7 + len(GAP)
def bi(b): return b + sum(1 for g in GAP if b >= g)
STB = int(OPT.get('stb', 4))      # core bundle of the prob stores (normal step)
P7B = int(OPT.get('p7', 3))       # core bundle of the normalization shift/insert
LS = int(OPT.get('ls', 0))        # 1: child loads before the prob stores ; 2: one merged store
NODISP = int(OPT.get('nodisp', 0))
BENCH = int(OPT.get('bench', 0))
ST1 = int(OPT.get('st1', 4))
KEEP = OPT.get('keep')
DROP = OPT.get('drop')      # timing experiments only: regex of ops to delete
SUBST = [x.split('>') for x in OPT.get('subst', '').split(';') if x]
if BENCH: NODISP = 1

R = dict(P='%r0', LIMIT='%r1', BUFLIMIT='%r2', PROBS='%r3', DICM1='%r4', DICPOS='%r5', BUF='%r6',
  RANGE='%r7', CODE='%r8', BOUND='%r9', RMK='%r10', PPOS='%r11', STATE='%r12', LITP='%r13', LITP2='%r14',
  LITPN='%r15', IMP='%r16', SX='%r17', SY='%r18', TTT='%r19', T0='%r20', T1='%r21', BYTE='%r22',
  N0='%r23', N1='%r24', SB='%r25', G0='%r26', KTOP='%r27', C2='%r28', C4='%r29', C6='%r30',
  PBMASK='%r31', LPH='%r32', LC9='%r33', LC4='%r34', LPM3='%r35', LITBASE='%r36', IMBASE='%r37',
  BUFLIM2='%r38', LITQ='%r39', NPX='%r40', NPY='%r41', PA='%r42', PB='%r43',
  LW2='%r44', LW3='%r45', LW4='%r46', LW5='%r47', LW6='%r48', LW7='%r49', W0='%r50', W1='%r51', CSAVE='%r51', RSAVE='%r55', MB='%r52', M48='%r53', PT='%r54', NV='%r51',
  B11='%g16', B3='%g17', RB='%g18', RB11='%g19', RB3='%g20', CB='%g21', XM0='%g22', XM1='%g23',
  A0='%g24', D0='%g25', D1='%g26', X1='%g27', X2='%g28', X3='%g29', X4='%g30', X5='%g31')
def f(s): return s.format(**R)

def parse(cls, text):
    t = f(text)
    pred = None
    if ' ? ' in t:
        t, pr = t.split(' ? ')
        pred = pr.strip().lstrip('~')
    op, rest = t.split(None, 1)
    toks = [x.strip() for x in rest.split(',')]
    if cls == 'st': srcs, dst = toks, None
    else: srcs, dst = toks[:-1], toks[-1]
    if op.startswith('merge'):         # merges a, b, dst, pred
        pred = dst.lstrip('~'); dst = srcs[-1]; srcs = srcs[:-1]
    srcs = [x for x in srcs if x.startswith('%')]
    if pred: srcs.append(pred)
    return srcs, dst

class Bundle:
    def __init__(s): s.ops = {}; s.extra = []; s.pls = []
    def emit(s, out):
        out.append('\t{')
        for l in s.extra: out.append('\t  ' + f(l))
        for l in s.pls:
            if DROP and re.search(DROP, 'pls'): continue
            if KEEP and not re.search(KEEP, 'pls'): continue
            out.append('\t  ' + l)
        for ch in sorted(s.ops):
            cls, text = s.ops[ch]
            if DROP and re.search(DROP, text): continue
            if KEEP and not re.search(KEEP, text) and 'r58' not in text: continue
            for a_, b_ in SUBST: text = text.replace(a_, b_)
            op, rest = f(text).split(None, 1)
            out.append('\t  %s,%d\t%s' % (op, ch, rest))
        out.append('\t}')

def pls_lines(terms):
    ins = []
    for a, b, d in terms:
        for x in (a, b):
            x = x.lstrip('~')
            if x[0] == 'p' and x not in ins: ins.append(x)
    assert len(ins) <= 4 and len(terms) <= 3
    L = ['pass\t%%pred%s, @p%d' % (x[1:], i) for i, x in enumerate(ins)]
    def loc(x):
        neg = '~' if x[0] == '~' else ''
        x = x.lstrip('~')
        return neg + ('@p%d' % ins.index(x) if x[0] == 'p' else '@p%d' % (4 + int(x[1:])))
    for k, (a, b, d) in enumerate(terms):
        L.append('landp\t%s, %s, @p%d' % (loc(a), loc(b), 4 + k))
        if d: L.append('pass\t@p%d, %%pred%s' % (4 + k, d[1:]))
    return L, ['%pred' + x[1:] for x in ins], ['%pred' + d[1:] for a, b, d in terms if d]

class Loop:
    def __init__(s):
        s.tl = []; s.pos = {}
        order = [(9, i) for i in range(bi(3) + 1, NB)] + [(k, i) for k in range(1, 9) for i in range(NB)] + [(9, i) for i in range(bi(3) + 1)]
        for n, key in enumerate(order):
            s.pos[key] = n; s.tl.append(Bundle())
        s.L = len(s.tl)
        s.w = {}          # reg -> list of (n, kind, ch) ; kind: cls or 'pls'
        s.placed = []     # (n, ch, cls, text)
        s.pre = []        # extras in the region before step 1 (replayed by the entry stub)
        s.ext = {}
    def wr(s, reg, n, kind, ch): s.w.setdefault(reg, []).append((n, kind, ch))
    def ready(s, reg, n, ch, cons):
        """is reg (as read by an op of class cons on channel ch in bundle n) available without a stall?"""
        ws = s.w.get(reg)
        if not ws: return True          # loop-invariant
        best = None
        for (wn, kind, wch) in ws:
            d = (n - wn) % s.L
            if d == 0: d = s.L            # same bundle: reads the previous value
            if best is None or d < best[0]: best = (d, [])
            if d == best[0]: best[1].append((kind, wch))
        d, lst = best
        for kind, wch in lst:
            if kind == 'pls': need = 1 if cons != 'ct' else 2
            elif kind == 'cmp': need = 2 if cons not in ('pls', 'ct') else (1 if cons == 'pls' else 3)
            else:
                need = LAT[kind]
                if kind in ('any', 'ld') and ch is not None and (wch < 3) != (ch < 3): need += 1      # measured: load -> other cluster needs 4
            if d < need: return False
        return True
    def put(s, key, ch, cls, text):
        n = s.pos[key] if isinstance(key, tuple) else key
        b = s.tl[n]
        assert ch not in b.ops and ch in CH[cls], (key, ch, text)
        b.ops[ch] = (cls, text)
        srcs, dst = parse(cls, text)
        if dst: s.wr(dst, n, cls, ch)
        s.placed.append((n, ch, cls, text))
        return n
    def pls(s, key, terms):
        n = s.pos[key]
        L, ins, outs = pls_lines(terms)
        assert not s.tl[n].pls
        s.tl[n].pls = L
        for o in outs: s.wr(o, n, 'pls', None)
        s.placed.append((n, None, 'pls', ' '.join(ins)))
    def ct(s, key, line, pred=None):
        n = s.pos[key]; s.tl[n].extra.append(line)
        if pred: s.placed.append((n, None, 'ct', pred))
    def auto(s, name, cls, text, deps=(), at=None, by=None):
        n = s.pos[at] if at else 0
        for d in deps: n = max(n, s.ext[d] + (1 if LAT[CH and s.extcls[d]] else 0))
        srcs, dst = parse(cls, text)
        while True:
            assert n < s.L, (name, 'no slot')
            done = False
            for ch in CH[cls]:
                if ch in s.tl[n].ops: continue
                if all(s.ready(r, n, ch, cls) for r in srcs):
                    done = True; break
            if done: break
            n += 1
        s.put(n, ch, cls, text)
        s.ext[name] = n
        if n < s.pos[(1, 0)]: s.pre.append((name, cls, text, deps))
        if by: assert n + LAT[cls] <= s.pos[by], (name, 'late', n, by)
    extcls = {}
    def verify(s):
        bad = []
        for (n, ch, cls, text) in s.placed:
            if cls in ('pls', 'ct'): srcs = text.split()
            else: srcs, _ = parse(cls, text)
            for r in srcs:
                if not s.ready(r, n, ch, cls): bad.append((n, ch, cls, text, r))
        return bad

def core(L, k):
    sreg = {1: 'C2', 2: 'SX', 3: 'SY', 4: 'SX', 5: 'SY', 6: 'SX', 7: 'SY', 8: 'SX'}
    snew = {1: 'SX', 2: 'SY', 3: 'SX', 4: 'SY', 5: 'SX', 6: 'SY', 7: 'SX', 8: 'SY'}
    P = lambda b, ch, cls, text: L.put((k, bi(b)), ch, cls, text)
    P(0, 0, 'cmp', 'cmpbsb {CODE}, {BOUND}, %pred0')
    P(0, 1, 'cmp', 'cmpbsb {BOUND}, {KTOP}, %pred1')
    P(0, 3, 'cmp', 'cmpbsb {RMK}, {BOUND}, %pred2')
    P(0, 2, 'any', 'shrs {BOUND}, 0xb, {B11}')
    P(0, 4, 'any', 'subs {RANGE}, {BOUND}, {RB}')
    P(0, 5, 'any', 'subs {CODE}, {BOUND}, {CB}')
    P(1, 0, 'any', 'shrs {BOUND}, 0x3, {B3}')
    P(1, 3, 'any', 'shrs {RB}, 0xb, {RB11}')
    P(1, 4, 'any', 'shrs {RB}, 0x3, {RB3}')
    # p7 = "no normalization" = ~(p0&p1) & ~(~p0&p2)
    L.pls((k, bi(1)), [('p0', 'p1', None), ('~p0', 'p2', None), ('~q0', '~q1', 'p7')])
    P(2, 0, 'any', 'merges {B11}, {B3}, {XM0}, %pred1')
    P(2, 3, 'any', 'merges {RB11}, {RB3}, {XM1}, %pred2')
    P(2, 1, 'any', 'merges {RB}, {BOUND}, {RANGE}, %pred0')
    P(2, 4, 'any', 'merges {CB}, {CODE}, {CODE}, %pred0')
    P(2, 2, 'any', 'merges {T1}, {T0}, {TTT}, %pred0')
    if k <= 8:
        sa, sb = ('C4', 'C6') if k == 1 else ('G0', 'SB')
        P(2, 5, 'any', 'merged {%s}, {%s}, {%s}, %%pred0' % (sb, sa, snew[k]))
    P(3, 1, 'mul', 'pmullw {XM0}, {T0}, {BOUND} ? %pred0')
    P(3, 4, 'mul', 'pmullw {XM1}, {T1}, {BOUND} ? ~%pred0')
    P(3, 0, 'any', 'shls {RANGE}, 0x8, {RANGE} ? ~%pred7')
    P(3, 3, 'any', 'insfs {CODE}, 0x218, {BYTE}, {CODE} ? ~%pred7')
    P(3, 2, 'any', 'subs {TTT}, 0x7e1, {A0}')
    if k <= 7:
        P(3, 5, 'any', 'addd {%s}, {%s}, {G0}' % (snew[k], snew[k]))
    st0 = 'sth {LITP}, {%s}, {N0} ? %%pred0' % sreg[k] if k <= 8 else 'sth {IMP}, 0x0, {N0} ? %pred0'
    st1 = 'sth {LITP}, {%s}, {N1} ? ~%%pred0' % sreg[k] if k <= 8 else None
    if k <= 6: lds = ['ldh {LITP}, {G0}, {T0}', 'ldh {LITP2}, {G0}, {T1}']
    elif k == 7: lds = ['ldh {IMP}, 0x0, {T0}', 'ldh {IMP}, 0x0, {T1}']
    elif k == 8: lds = ['ldh {LITPN}, 0x2, {T0}', None]
    else: lds = ['ldh {LITPN}, 0x4, {T0}', 'ldh {LITPN}, 0x6, {T1}']
    if LS == 0:
        P(STB, 2, 'st', st0)
        if st1: P(STB, 5, 'st', st1)
        P(4, 0, 'any', 'sars {A0}, 0x5, {D0}')
        P(4, 1, 'any', 'shrs {TTT}, 0x5, {D1}')
        P(4, 3, 'any', 'addd {BUF}, 0x1, {BUF} ? ~%pred7')
        if k <= 7: P(4, 4, 'any', 'addd {G0}, 0x2, {SB}')
        P(5, 0, 'any', 'subs {RANGE}, {KTOP}, {RMK}')
        P(5, 1, 'any', 'subs {TTT}, {D0}, {N0}')
        P(5, 2, 'any', 'subs {TTT}, {D1}, {N1}')
        P(5, 3, 'ld', lds[0])
        if lds[1]: P(5, 5, 'ld', lds[1])
        P(6, 3, 'ld', 'ldb {BUF}, 0x0, {BYTE}')
    elif LS == 1:
        # loads at B4, stores at B5 (they read N0/N1 before the same bundle rewrites them)
        P(4, 0, 'any', 'sars {A0}, 0x5, {D0}')
        P(4, 1, 'any', 'shrs {TTT}, 0x5, {D1}')
        P(4, 2, 'any', 'addd {BUF}, 0x1, {BUF} ? ~%pred7')
        P(4, 3, 'ld', lds[0])
        if k <= 7: P(4, 4, 'any', 'addd {G0}, 0x2, {SB}')
        if lds[1]: P(4, 5, 'ld', lds[1])
        P(5, 0, 'any', 'subs {RANGE}, {KTOP}, {RMK}')
        P(5, 1, 'any', 'subs {TTT}, {D0}, {N0}')
        P(5, 2, 'st', st0)
        if st1: P(5, 5, 'st', st1)
        P(6, 1, 'any', 'subs {TTT}, {D1}, {N1}')
        P(6, 3, 'ld', 'ldb {BUF}, 0x0, {BYTE}')
    else:
        # one unpredicated store of the merged new value
        P(4, 2, 'any', 'merges {N1}, {N0}, {NV}, %pred0')
        P(4, 0, 'any', 'sars {A0}, 0x5, {D0}')
        P(4, 1, 'any', 'shrs {TTT}, 0x5, {D1}')
        P(4, 3, 'any', 'addd {BUF}, 0x1, {BUF} ? ~%pred7')
        if k <= 7: P(4, 4, 'any', 'addd {G0}, 0x2, {SB}')
        P(5, 0, 'any', 'subs {RANGE}, {KTOP}, {RMK}')
        P(5, 1, 'any', 'subs {TTT}, {D0}, {N0}')
        P(5, 2, 'st', ('sth {LITP}, {%s}, {NV}' % sreg[k]) if k <= 8 else 'sth {IMP}, 0x0, {NV} ? %pred0')
        P(5, 3, 'ld', lds[0])
        if lds[1]: P(5, 5, 'ld', lds[1])
        P(6, 1, 'any', 'subs {TTT}, {D1}, {N1}')
        P(6, 3, 'ld', 'ldb {BUF}, 0x0, {BYTE}')

def core_m(L, k):
    sreg = {1: 'C2', 2: 'SX', 3: 'SY', 4: 'SX', 5: 'SY', 6: 'SX', 7: 'SY', 8: 'SX'}
    snew = {1: 'SX', 2: 'SY', 3: 'SX', 4: 'SY', 5: 'SX', 6: 'SY', 7: 'SX', 8: 'SY'}
    nreg = {k: ('NPY' if k % 2 else 'NPX') for k in range(1, 10)}
    P = lambda b, ch, cls, text: L.put((k, bi(b)), ch, cls, text)
    P(0, 0, 'cmp', 'cmpbsb {CODE}, {BOUND}, %pred0')
    P(0, 1, 'cmp', 'cmpbsb {BOUND}, {KTOP}, %pred1')
    P(0, 3, 'cmp', 'cmpbsb {RMK}, {BOUND}, %pred2')
    P(0, 2, 'any', 'shrs {BOUND}, 0xb, {B11}')
    P(0, 4, 'any', 'subs {RANGE}, {BOUND}, {RB}')
    P(0, 5, 'any', 'subs {CODE}, {BOUND}, {CB}')
    P(1, 0, 'any', 'shrs {BOUND}, 0x3, {B3}')
    P(1, 3, 'any', 'shrs {RB}, 0xb, {RB11}')
    P(1, 4, 'any', 'shrs {RB}, 0x3, {RB3}')
    L.pls((k, bi(2)), [('p0', 'p1', None), ('~p0', 'p2', None), ('~q0', '~q1', 'p7')])
    P(2, 0, 'any', 'merges {B11}, {B3}, {XM0}, %pred1')
    P(2, 3, 'any', 'merges {RB11}, {RB3}, {XM1}, %pred2')
    P(2, 1, 'any', 'merges {RB}, {BOUND}, {RANGE}, %pred0')
    P(2, 4, 'any', 'merges {CB}, {CODE}, {CODE}, %pred0')
    P(2, 2, 'any', 'merges {T1}, {T0}, {TTT}, %pred0')
    sa, sb = ('C4', 'C6') if k == 1 else ('G0', 'SB')
    P(2, 5, 'any', 'merged {%s}, {%s}, {%s}, %%pred0' % (sb, sa, snew[k]))
    if k <= 6:
        # p13 = decoded bit differs from the match bit ; pred(15+k) = "match bit k is 0"
        z = 'p%d' % (15 + k); zn = 'p%d' % (16 + k)
        L.pls((k, bi(1)), [('p0', z, None), ('~p0', '~' + z, None), ('~q0', '~q1', 'p13')])
        # p14 = still matching ; p15 / p24 = child A / child B continues the match
        L.pls((k, bi(3)), [('p14', '~p13', 'p14'), ('q0', zn, 'p15'), ('q0', '~' + zn, 'p24')])
    P(3, 1, 'mul', 'pmullw {XM0}, {T0}, {BOUND} ? %pred0')
    P(3, 4, 'mul', 'pmullw {XM1}, {T1}, {BOUND} ? ~%pred0')
    P(4, 1, 'any', 'shls {RANGE}, 0x8, {RANGE} ? ~%pred7')
    P(4, 3, 'any', 'insfs {CODE}, 0x218, {BYTE}, {CODE} ? ~%pred7')
    e1 = (k == 1 and ST1 == 3)     # root store one bundle earlier: a load 2 bundles after a store into the same 16 bytes costs ~12 cycles
    P(3, 0 if e1 else 2, 'any', 'subs {TTT}, 0x7e1, {A0}')
    if k <= 7:
        P(3, 3 if e1 else 5, 'any', 'addd {%s}, {%s}, {G0}' % (snew[k], snew[k]))
    P(3 if e1 else 4, 2, 'st', 'sth {%s}, {%s}, {N0} ? %%pred0' % (nreg[k], sreg[k]))
    P(3 if e1 else 4, 5, 'st', 'sth {%s}, {%s}, {N1} ? ~%%pred0' % (nreg[k], sreg[k]))
    P(5, 3, 'any', 'addd {BUF}, 0x1, {BUF} ? ~%pred7')
    if k <= 7:
        P(4, 4, 'any', 'addd {G0}, 0x2, {SB}')
        P(4, 0, 'any', 'merged {PB}, {PA}, {%s}, %%pred0' % nreg[k + 1])
    # loads go to cluster A (channels 0 / 2): their only early reader is the TTT merge on channel 2
    P(5, 2 if k <= 6 else 0, 'any', 'subs {RANGE}, {KTOP}, {RMK}')
    P(5, 4, 'any', 'sars {A0}, 0x5, {D0}')
    P(5, 5, 'any', 'shrs {TTT}, 0x5, {D1}')
    if k <= 6:
        P(5, 0, 'any', 'merged {LITP}, {LW%d}, {PA}, %%pred15' % (k + 1))
        P(5, 1, 'any', 'merged {LITP}, {LW%d}, {PB}, %%pred24' % (k + 1))
    P(6, 4, 'any', 'subs {TTT}, {D0}, {N0}')
    P(6, 5, 'any', 'subs {TTT}, {D1}, {N1}')
    P(6, 3, 'ld', 'ldb {BUF}, 0x0, {BYTE}')
    if k <= 6:
        P(6, 0, 'ld', 'ldh {PA}, {G0}, {T0}')
        P(6, 2, 'ld', 'ldh {PB}, {SB}, {T1}')
    elif k == 7:
        P(6, 0, 'ld', 'ldh {IMP}, 0x0, {T0}')
        P(6, 2, 'ld', 'ldh {IMP}, 0x0, {T1}')
    else:
        P(6, 0, 'ld', 'ldh {LITPN}, 0x2, {T0}')

def build(matched=False):
    L = Loop()
    for k in range(1, 9): (core_m if matched else core)(L, k)
    if not matched:
        core(L, 9)
        if LAZY:
            L.put((9, bi(1)), 2, 'any', 'adds {RANGE}, 0x0, {RSAVE}')
            L.put((9, bi(1)), 5, 'any', 'adds {CODE}, 0x0, {CSAVE}')
    X = L.auto
    def XX(name, cls, text, deps=(), at=None, by=None):
        L.extcls[name] = cls
        # dependency -> earliest bundle (producer bundle + its latency); cluster effects are checked by ready()
        n0 = L.pos[at] if at else 0
        for d in deps: n0 = max(n0, L.ext[d] + max(LAT[L.extcls[d]], 1 if L.extcls[d] == 'st' else 0))
        srcs, dst = parse(cls, text)
        n = n0
        while True:
            assert n < L.L, (name, 'no slot')
            ch = None
            for c in CH[cls]:
                if c in L.tl[n].ops: continue
                o_ = L.tl[n].ops
                if cls == 'st' and ((c == 2 and 3 in o_ and o_[3][0] == 'ld') or (c == 5 and 0 in o_ and o_[0][0] == 'ld')): continue   # assembler: store ch2 + load ch3 prohibited
                if all(L.ready(r, n, c, cls) for r in srcs): ch = c; break
            if ch is not None: break
            n += 1
        L.put(n, ch, cls, text); L.ext[name] = n
        if n < L.pos[(1, 0)]: L.pre.append((name, cls, text, list(deps)))
        if by: assert n + LAT[cls] <= L.pos[by], (name, 'late', n, L.pos[by])
    X = XX
    if matched:
        X('st_c', 'cmp', 'cmpbdb {STATE}, 0xa, %pred8')
        X('st_s', 'any', 'subd {STATE}, 0x6, {STATE}', ['st_c'])
        X('st_z', 'any', 'addd {STATE}, 0x3, {STATE} ? %pred8', ['st_s'])
    else:
        X('st_c', 'cmp', 'cmpbdb {STATE}, 0x4, %pred8')
        X('st_s', 'any', 'subd {STATE}, 0x3, {STATE}', ['st_c'])
        X('st_z', 'any', 'subd {STATE}, {STATE}, {STATE} ? %pred8', ['st_s'])
    X('ppos', 'any', 'adds {PPOS}, 0x1, {PPOS}')
    X('dpos', 'any', 'addd {DICPOS}, 0x1, {DICPOS}')
    X('dcmp', 'cmp', 'cmpbdb {DICPOS}, {LIMIT}, %pred9', ['dpos'])
    X('litp', 'any', 'addd {LITPN}, 0x0, {LITP}', by=(1, bi(4)))
    X('litp2', 'any', 'addd {LITPN}, 0x2, {LITP2}', by=(1, bi(5)))
    X('ps1', 'any', 'andd {PPOS}, {PBMASK}, {X1}', ['ppos'])
    X('ps2', 'any', 'shld {X1}, 0x5, {X1}', ['ps1'])
    X('st2', 'any', 'shld {STATE}, 0x1, {X2}', ['st_z'])
    X('ps3', 'any', 'addd {X1}, {X2}, {X1}', ['ps2', 'st2'])
    X('imp', 'any', 'addd {IMBASE}, {X1}, {IMP}', ['ps3'], by=(7, bi(5)))
    X('q1', 'any', 'andd {PPOS}, {LPH}, {X3}', ['ppos'])
    X('q2', 'any', 'shld {X3}, {LC9}, {X3}', ['q1'])
    X('q3', 'any', 'shld {X3}, 0x1, {X4}', ['q2'])
    X('q4', 'any', 'addd {X3}, {X4}, {X3}', ['q3'])
    X('litq', 'any', 'addd {LITBASE}, {X3}, {LITQ}', ['q4'])
    X('y1', 'any', 'shld {SY}, {LC4}, {X5}', ['litp2'], at=(4, bi(3)))
    X('y2', 'any', 'andd {X5}, {LPM3}, {X5}', ['y1'])
    X('y3', 'any', 'shld {X5}, 0x1, {X4}', ['y2', 'q4'])
    X('y4', 'any', 'addd {X5}, {X4}, {X5}', ['y3'])
    X('litpn', 'any', 'addd {LITQ}, {X5}, {LITPN}', ['y4', 'litq'], by=(8, bi(5)))
    X('bcmp', 'cmp', 'cmpbdb {BUF}, {BUFLIM2}, %pred10', at=(7, bi(0)), by=(8, bi(5)))
    X('sym', 'any', 'shrd {SY}, 0x1, {X1}', ['imp'], at=(8, bi(3)))
    X('stb', 'st', 'stb {DICM1}, {DICPOS}, {X1}', ['sym'], by=(9, bi(1)))
    assert L.ext['litpn'] > L.pos[(1, bi(6))] and L.ext['litp'] >= 0
    L.pls((8, NB - 1), [('p9', 'p10', 'p11')])
    if matched:
        for i in range(bi(3) + 1): assert not L.tl[L.pos[(9, i)]].ops, 'extras spilled past the matched steps'
    else:
        L.ct((9, bi(1)), 'ct\t%ctpr2 ? ~%pred11', '%pred11')
        if NODISP:
            L.ct((9, bi(3)), 'ct\t%ctpr2 ? ~%pred0', '%pred0')
            L.ct((9, NB - 1), 'ct\t%ctpr1')
        else:
            L.ct((9, bi(3)), 'ct\t%ctpr3 ? ~%pred0', '%pred0')
            L.ct((8, NB - 1), 'ct\t%ctpr1')
            L.tl[L.pos[(1, 0)]].extra.append('disp\t%ctpr1, .L_s9')
    return L

def seq(ops):
    """simple scheduler for straight-line code: ops = [(name, cls, text, deps)] -> bundles"""
    bs = []; ready = {}
    for op in ops:
        name, cls, text, deps = op[:4]
        n = max([ready[d] for d in deps] + [op[4] if len(op) > 4 else 0])
        while True:
            while len(bs) <= n: bs.append(Bundle())
            ch = next((c for c in CH[cls] if c not in bs[n].ops), None)
            if ch is not None: break
            n += 1
        bs[n].ops[ch] = (cls, text); ready[name] = n + max(LAT[cls], 1)
    for _ in range(3): bs.append(Bundle())
    return bs, ready

def bench():
    L = build(BENCH == 2)
    out = []; A = out.append
    A('\t.file\t"kern2.s"'); A('\t.ignore\tld_st_style'); A('\t.ignore\tstrict_delay'); A('\t.text')
    A('\t.global\tkern2'); A('\t.type\tkern2, #function'); A('\t.align\t8')
    A('kern2:')
    A('\t{\n\t  setwd\twsz = 0x20, nfx = 0x1, dbl = 0x1\n\t  addd,0\t%r0, 0x0, %r60\n\t  addd,1\t%r1, 0x0, %r58\n\t}')
    for i in range(3, 56, 3):
        A('\t{\n' + ''.join('\t  ldd,%d\t%%r60, 0x%x, %%r%d\n' % ((0, 2, 3)[j], 8 * (i + j), i + j) for j in range(3) if i + j < 56) + '\t}')
    A('\t{\n\t  ldd,0\t%r60, 0x0, %r0\n\t  ldd,2\t%r60, 0x8, %r1\n\t  ldd,3\t%r60, 0x10, %r2\n\t  disp\t%ctpr1, .L_s1\n\t}')
    for g in range(16, 32, 4):
        A('\t{\n' + ''.join('\t  addd,%d\t0x0, 0x0, %%g%d\n' % (j, g + j) for j in range(4)) + '\t}')
    A('\t{\n\t  nop 4\n\t  cmpbdb,0\t%r5, %r1, %pred9\n\t  cmpbdb,1\t%r6, %r38, %pred10\n\t  cmpbsb,3\t%r8, %r9, %pred0\n\t}')
    tl = L.tl
    # loop counter: free slots of step 8, bundle 1
    b = tl[L.pos[(8, bi(1))]]
    free = [c for c in (2, 5, 0, 3, 1, 4) if c not in b.ops]
    b.ops[free[0]] = ('any', 'subd %r58, 0x1, %r58')
    cf = [c for c in (0, 1, 3, 4) if c not in b.ops][0]
    b.ops[cf] = ('cmp', 'cmpedb %r58, 0x1, %pred30')
    KL = 8 if BENCH == 2 else 9
    for k in range(1, KL + 1):
        A('.L_s%d:' % k)
        for i in range(NB):
            bb = tl[L.pos[(k, i)]]
            bb.extra = [x for x in bb.extra if not x.startswith('ct') and not x.startswith('disp')]
            if (k, i) == (KL, NB - 1): bb.extra.append('ct\t%ctpr1 ? ~%pred30')
            bb.emit(out)
    A('\t{\n\t  nop 3\n\t  return\t%ctpr3\n\t  addd,0\t%r7, %r8, %r0\n\t}')
    A('\t{\n\t  ct\t%ctpr3\n\t}')
    A('\t.size\tkern2, .- kern2')
    print('\n'.join(out))

def main():
    if BENCH: return bench()
    L = build(False); M = build(True)
    out = []; A = out.append
    A('/* LzmaDecOpt.s -- e2k (elbrus-v5) ASM part of the LZMA decoder: LzmaDec_E2k_Run()')
    A('   2026-12-08 : Anton Palgunov : Public domain')
    A('   It was generated by Asm/e2k/LzmaDecOpt_gen.py (python3 LzmaDecOpt_gen.py > LzmaDecOpt.s).')
    A('   See the description of LzmaDec_E2k_Run() / LzmaDec_E2k_Help() in C/LzmaDec.c */')
    A('')
    A('\t.file\t"LzmaDecOpt.s"'); A('\t.ignore\tld_st_style'); A('\t.ignore\tstrict_delay'); A('\t.text')
    A('\t.global\tLzmaDec_E2k_Run'); A('\t.type\tLzmaDec_E2k_Run, #function'); A('\t.align\t8')
    A('LzmaDec_E2k_Run:')
    A(f('\t{{\n\t  setwd\twsz = 0x20, nfx = 0x1, dbl = 0x1\n\t  setbn\trsz = 0x3, rbs = 0x1c, rcur = 0x0\n\t  getsp,0\t_f32s,_lts1 0xffffffe0, {X1}\n\t}}'))
    pro = [
      ('probs', 'ld', 'ldd {P}, 0x10, {PROBS}', []),
      ('dic', 'ld', 'ldd {P}, 0x18, {DICM1}', []),
      ('lc', 'ld', 'ldb {P}, 0x0, {X1}', []),
      ('lp', 'ld', 'ldb {P}, 0x1, {X2}', []),
      ('pb', 'ld', 'ldb {P}, 0x2, {X3}', []),
      ('one', 'any', 'addd 0x0, 0x1, {X4}', []),
      ('c100', 'any', 'addd 0x0, 0x100, {X5}', []),
      ('ktop', 'any', 'adds 0x0, 0x1000000, {KTOP}', []),
      ('c2', 'any', 'addd 0x0, 0x2, {C2}', []),
      ('c4', 'any', 'addd 0x0, 0x4, {C4}', []),
      ('c6', 'any', 'addd 0x0, 0x6, {C6}', []),
      ('bl2', 'any', 'subd {BUFLIMIT}, 0x2, {BUFLIM2}', []),
      ('m48', 'any', 'addd 0x0, 0xffffffffffff, {M48}', []),
      ('dm1', 'any', 'subd {DICM1}, 0x1, {DICM1}', ['dic']),
      ('litbase', 'any', 'addd {PROBS}, 0x280, {LITBASE}', ['probs']),
      ('imbase', 'any', 'subd {PROBS}, 0x200, {IMBASE}', ['probs']),
      ('pbm', 'any', 'shld {X4}, {X3}, {PBMASK}', ['pb', 'one']),
      ('pbm2', 'any', 'subd {PBMASK}, 0x1, {PBMASK}', ['pbm']),
      ('lph', 'any', 'shld {X4}, {X2}, {LPH}', ['lp', 'one']),
      ('lph2', 'any', 'subd {LPH}, 0x1, {LPH}', ['lph']),
      ('lc9', 'any', 'addd {X1}, 0x9, {LC9}', ['lc']),
      ('lc4', 'any', 'addd {X1}, 0x4, {LC4}', ['lc']),
      ('lc1', 'any', 'addd {X1}, 0x1, {G0}', ['lc']),
      ('m1', 'any', 'shld {X5}, {X2}, {SB}', ['c100', 'lp']),
      ('m2', 'any', 'shrd {X5}, {X1}, {N0}', ['c100', 'lc']),
      ('m3', 'any', 'subd {SB}, {N0}, {SB}', ['m1', 'm2']),
      ('m4', 'any', 'andd {SB}, 0xf0, {SB}', ['m3']),
      ('m5', 'any', 'shld {SB}, {G0}, {LPM3}', ['m4', 'lc1']),
      ('a0', 'any', 'addd {P}, 0x0, %b[0]', ['m5']),
      ('a1', 'any', 'addd {LIMIT}, 0x0, %b[1]', ['m5']),
      ('a2', 'any', 'addd {BUFLIMIT}, 0x0, %b[2]', ['m5']),
      ('a3', 'any', 'addd 0x0, 0x0, %b[3]', ['m5']),
    ]
    bs, _ = seq(pro)
    bs[0].extra.append('disp\t%ctpr1, LzmaDec_E2k_Help')
    for b in bs: b.emit(out)
    A('\t{\n\t  call\t%ctpr1, wbs = 0x1c\n\t}')
    A('.L_after:')
    GATE = 5
    def entry(LL, ops, gated):
        dep0 = {'ppos': ['ppos0'], 'st_c': ['state'], 'dpos': ['dicpos'], 'litp': ['litpn2'], 'litp2': ['litpn2']}
        have = set(o[0] for o in ops)
        for name, cls, text, deps in LL.pre:
            d = [x for x in deps if x in LL.ext and LL.ext[x] < LL.pos[(1, 0)]] + [x for x in dep0.get(name, []) if x in have]
            o = (name, cls, text, d)
            if gated and name in ('ppos', 'st_s', 'st_z', 'dpos'): o = o + (GATE,)
            ops.append(o)
        rd = ['range'] if 'range' in have else []
        tail = [
          ('byte', 'ld', 'ldb {BUF}, 0x0, {BYTE}', ['buf'] if 'buf' in have else []),
          ('r11', 'any', 'shrs {RANGE}, 0xb, {B11}', rd),
          ('bound', 'mul', 'pmullw {B11}, {TTT}, {BOUND}', ['r11', 'ttt']),
          ('rmk', 'any', 'subs {RANGE}, {KTOP}, {RMK}', rd),
          ('ea0', 'any', 'subs {TTT}, 0x7e1, {A0}', ['ttt']),
          ('ed1', 'any', 'shrs {TTT}, 0x5, {D1}', ['ttt']),
          ('ed0', 'any', 'sars {A0}, 0x5, {D0}', ['ea0']),
          ('en1', 'any', 'subs {TTT}, {D1}, {N1}', ['ed1']),
          ('en0', 'any', 'subs {TTT}, {D0}, {N0}', ['ed0']),
        ]
        return seq(ops + tail)
    # ---- return from the helper: (pointer to the first literal prob) | matchByte << 48 | kind << 56
    #      kind 0: matched literal (the usual case), 3: normal literal, 1 / 2: stop (ok / data error)
    wr = {0: 'W0', 1: 'W1'}
    for j in range(2, 8): wr[j] = 'LW%d' % j
    ms = [
      ('pt', 'any', 'andd %b[0], {M48}, {PT}', []),
      ('range', 'ld', 'ldw {P}, 0x38, {RANGE}', []),
      ('st', 'any', 'shrd %b[0], 0x38, {X1}', []),
      ('mbx', 'any', 'shrd %b[0], 0x30, {MB}', []),
      ('ttt', 'ld', 'ldh {PT}, 0x0, {TTT}', ['pt']),
      ('stc', 'cmp', 'cmpedb {X1}, 0x0, %pred12', ['st']),
      ('buf', 'ld', 'ldd {P}, 0x30, {BUF}', []),
      ('code', 'ld', 'ldw {P}, 0x3c, {CODE}', []),
      ('state', 'ld', 'ldw {P}, 0x58, {STATE}', []),
      ('dicpos', 'ld', 'ldd {P}, 0x28, {DICPOS}', []),
      ('ppos0', 'ld', 'ldw {P}, 0x40, {PPOS}', []),
      ('np1', 'any', 'subd {PT}, 0x2, {NPY}', ['pt']),
      ('ma0', 'any', 'shrd %b[0], 0x2e, {W0}', []),
      ('mb0', 'any', 'andd {W0}, 0x200, {W0}', ['ma0']),
      ('ma1', 'any', 'shrd %b[0], 0x2d, {W1}', []),
      ('mb1', 'any', 'andd {W1}, 0x200, {W1}', ['ma1']),
      ('z1', 'cmp', 'cmpandesb {MB}, 0x80, %pred16', ['mbx']),
      ('litpn', 'any', 'subd {NPY}, 0x200, {LITPN}', ['np1']),
      ('litpn2', 'any', 'subd {LITPN}, {W0}, {LITPN}', ['litpn', 'mb0']),
      ('lwa1', 'any', 'subd {W1}, {W0}, {W1}', ['mb1', 'mb0']),
      ('lwb1', 'any', 'addd {W1}, {NPY}, {W1}', ['lwa1', 'np1']),
      ('pa', 'any', 'merged {LITPN}, {W1}, {PA}, %pred16', ['litpn2', 'lwb1', 'z1']),
      ('pb', 'any', 'merged {W1}, {LITPN}, {PB}, %pred16', ['litpn2', 'lwb1', 'z1']),
      ('t0', 'ld', 'ldh {PA}, 0x4, {T0}', ['pa']),
      ('t1', 'ld', 'ldh {PB}, 0x6, {T1}', ['pb']),
      ('mm', 'cmp', 'cmpedb {P}, {P}, %pred14', []),
    ]
    for j in range(2, 9):
        ms.append(('z%d' % j, 'cmp', 'cmpandesb {MB}, 0x%x, %%pred%d' % (1 << (8 - j), 15 + j), ['mbx']))
    for j in range(2, 8):
        r = wr[j]
        ms.append(('ma%d' % j, 'any', 'shrd %%b[0], 0x%x, {%s}' % (46 - j, r), []))
        ms.append(('mb%d' % j, 'any', 'andd {%s}, 0x200, {%s}' % (r, r), ['ma%d' % j]))
        ms.append(('lwa%d' % j, 'any', 'subd {%s}, {W0}, {%s}' % (r, r), ['mb%d' % j, 'mb0']))
        ms.append(('lwb%d' % j, 'any', 'addd {%s}, {NPY}, {%s}' % (r, r), ['lwa%d' % j, 'np1']))
    bs, rdy = entry(M, ms, True)
    assert rdy['stc'] == 3 and rdy['ppos'] >= GATE and len(bs) > GATE, (rdy['stc'], len(bs))
    bs[0].extra.append('disp\t%ctpr1, .L_other'); bs[1].extra.append('disp\t%ctpr2, ' + ('.L_exit' if NODISP else '.L_limit')); bs[2].extra.append('disp\t%ctpr3, ' + ('.L_s9' if NODISP else '.L_match'))
    bs[GATE - 1].extra.append('ct\t%ctpr1 ? ~%pred12')
    while bs and not bs[-1].ops and not bs[-1].extra: bs.pop()
    for b in bs: b.emit(out)
    M.tl[M.pos[(1, 0)]].extra.append('disp\t%ctpr1, ' + ('.L_s1' if NODISP else '.L_s9'))
    if NODISP: M.tl[M.pos[(8, NB - 1)]].extra.append('ct\t%ctpr3')
    for k in range(1, 9):
        A('.L_m%d:' % k)
        for i in range(NB): M.tl[M.pos[(k, i)]].emit(out)
    if NODISP:
        A('.L_exit:')      # only reached by a jump (the matched steps jump over it)
        A('\t{\n\t  disp\t%ctpr1, .L_limit\n\t}')
        A('\t{\n\t  nop 1\n\t}')
        A('\t{\n\t  ct\t%ctpr1 ? ~%pred11\n\t}')
        A('\t{\n\t  disp\t%ctpr1, .L_match\n\t}')
        A('\t{\n\t  nop 1\n\t}')
        A('\t{\n\t  ct\t%ctpr1\n\t}')
    for k in ([1, 2, 3, 4, 5, 6, 7, 8, 9] if NODISP else [9, 1, 2, 3, 4, 5, 6, 7, 8]):
        A('.L_s%d:' % k)
        for i in range(NB): L.tl[L.pos[(k, i)]].emit(out)
    A('.L_match:')
    mt = [
      ('b', 'any', 'addd {BUF}, 0x%x, {BUF} ? ~%%pred7' % (0 if LAZY else 1), []),
      ('s2', 'st', 'std {P}, 0x28, {DICPOS}', []),
      ('s3', 'st', 'stw {P}, 0x40, {PPOS}', []),
      ('s4', 'st', 'stw {P}, 0x58, {STATE}', []),
      ('s5', 'st', 'stw {P}, 0x38, {%s}' % ('RSAVE' if LAZY else 'RANGE'), []),
      ('s6', 'st', 'stw {P}, 0x3c, {%s}' % ('CSAVE' if LAZY else 'CODE'), []),
      ('s1', 'st', 'std {P}, 0x30, {BUF}', ['b']),
      ('a0', 'any', 'addd {P}, 0x0, %b[0]', []),
      ('a1', 'any', 'addd {LIMIT}, 0x0, %b[1]', []),
      ('a2', 'any', 'addd {BUFLIMIT}, 0x0, %b[2]', []),
      ('a3', 'any', 'addd 0x0, 0x1, %b[3]', []),
    ]
    bs, _ = seq(mt)
    bs[0].extra.append('disp\t%ctpr1, LzmaDec_E2k_Help')
    for b in bs: b.emit(out)
    A('\t{\n\t  call\t%ctpr1, wbs = 0x1c\n\t}')
    A('\t{\n\t  nop 2\n\t  disp\t%ctpr1, .L_after\n\t}')
    A('\t{\n\t  ct\t%ctpr1\n\t}')
    A('.L_limit:')
    lm = [
      ('z', 'any', 'addd 0x0, 0x0, {X1}', []),
      ('s1', 'st', 'std {P}, 0x30, {BUF}', []),
      ('s2', 'st', 'std {P}, 0x28, {DICPOS}', []),
      ('s3', 'st', 'stw {P}, 0x40, {PPOS}', []),
      ('s4', 'st', 'stw {P}, 0x58, {STATE}', []),
      ('s5', 'st', 'stw {P}, 0x38, {RANGE}', []),
      ('s6', 'st', 'stw {P}, 0x3c, {CODE}', []),
      ('s7', 'st', 'stw {P}, 0x5c, {X1}', ['z']),
      ('rv', 'any', 'addd 0x0, 0x0, %r0', ['s7']),
    ]
    bs, _ = seq(lm)
    bs[0].extra.append('return\t%ctpr3')
    bs[-1].extra.append('ct\t%ctpr3')
    for b in bs: b.emit(out)
    # ---- not a matched literal: normal literal (stream start / resume) or stop
    A('.L_other:')
    A(f('\t{{\n\t  disp\t%ctpr1, .L_nstub\n\t  cmpedb,0\t{X1}, 0x3, %pred12\n\t  subd,1\t{X1}, 0x1, {X3}\n\t  subd,2\t{PT}, 0x2, {LITPN}\n\t}}'))
    A('\t{\n\t  nop 2\n\t  return\t%ctpr3\n\t}')
    A('\t{\n\t  ct\t%ctpr1 ? %pred12\n\t}')
    A(f('\t{{\n\t  nop 3\n\t  addd,0\t{X3}, 0x0, %r0\n\t}}'))
    A('\t{\n\t  ct\t%ctpr3\n\t}')
    A('.L_nstub:')
    ns = [
      ('ttt', 'ld', 'ldh {LITPN}, 0x2, {TTT}', []),
      ('t0', 'ld', 'ldh {LITPN}, 0x4, {T0}', []),
      ('t1', 'ld', 'ldh {LITPN}, 0x6, {T1}', []),
    ]
    bs, _ = entry(L, ns, False)
    bs[0].extra.append('disp\t%ctpr1, .L_s1'); bs[1].extra.append('disp\t%ctpr2, ' + ('.L_exit' if NODISP else '.L_limit')); bs[2].extra.append('disp\t%ctpr3, ' + ('.L_s9' if NODISP else '.L_match'))
    bs[-1].extra.append('ct\t%ctpr1')
    for b in bs: b.emit(out)
    A('\t.size\tLzmaDec_E2k_Run, .- LzmaDec_E2k_Run')
    print('\n'.join(out))
    for nm, LL in (('normal', L), ('matched', M)):
        inv = {v: k for k, v in LL.pos.items()}
        sys.stderr.write(nm + ' extras: ' + ' '.join('%s@%d:%d' % ((n,) + inv[p]) for n, p in LL.ext.items()) + '\n')
        for b in LL.verify(): sys.stderr.write('STALL %s ch%s %s  <- %s\n' % (inv[b[0]], b[1], f(b[3]), b[4]))

main()
