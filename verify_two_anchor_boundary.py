"""Construct and independently check the two-anchor extension."""
from collections import Counter
from itertools import product
from random import Random


def build(edges, leaves, u=0, v=1):
    m = len(leaves)
    M = m-1+sum(leaves)
    assert leaves[u] >= 18*m and leaves[v] >= 18*m
    adj = [[] for _ in leaves]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    assert u in adj[v]
    P = {u:None, v:None}
    B = {u:False, v:True}
    order = [u,v]
    for i in order:
        for j in adj[i]:
            if j not in P:
                P[j] = i
                B[j] = not B[i]
                order.append(j)
    assert len(order)==m
    roots = {u,v}
    q = list(leaves)
    S = {i for i in order if (len(adj[i])+q[i])%2==0}
    assert M%2==0 or S!=roots
    z = None
    if M%2 and sum(B[i] for i in S)%2:
        z = next(iter(S-roots))
    c = {u:0,v:0}
    for i in order[2:]:
        c[i] = 4*m-7 if i==z else 4*(len(c)-2)+2
    W = max(c.values())
    F = {i:M-c[i] if B[i] else c[i] for i in order}
    assert sum(F[i] for i in S)%2==0
    assigned = []
    def put(i,x):
        assert q[i]>0 and 0<=x<=M
        q[i]-=1
        assigned.append((i,x))
    t = {i:c[i]+c[P[i]] for i in order[2:]}
    L = 1+max(t.values(),default=0)
    done = set()
    for i in order[2:]:
        p = P[i]
        put(p,t[i] if B[i] else M-t[i])
        done.add(c[i])
        done.add(t[i])
        if p not in roots:
            a = v if B[i] else u
            put(a,c[i] if B[i] else M-c[i])
            put(a,M-t[i] if B[i] else t[i])
    for i in order[2:]:
        if i!=z and q[i]%2:
            y = c[i]//2
            assert y not in done
            done.add(y)
            put(i,M-y if B[i] else y)
            put(v if B[i] else u,y if B[i] else M-y)
    for y in range(1,L):
        if y not in done:
            a = u if leaves[u]-q[u] <= leaves[v]-q[v] else v
            put(a,y)
            put(a,M-y)
    # With a greedy load choice forced boundary costs must also be bounded.
    assert max(leaves[a]-q[a] for a in roots)<=L
    lo = L
    for side in (False,True):
        a = u if side else v
        cells = set()
        start = top = 0
        for i in sorted(order[2:],key=c.get):
            if B[i]!=side or q[i]<2:
                continue
            top = c[i]
            pairs = q[i]//2
            for j in range(start,start+pairs):
                x,y = lo+j+top,M-lo-j
                if side:
                    x,y = M-x,M-y
                put(i,x)
                put(i,y)
                cells.update([x,y])
            start += pairs
        for j in range(start+top):
            for x in (lo+j,M-lo-j):
                if x not in cells:
                    put(a,x)
        lo += start+top
    hi = M-lo
    if z is not None:
        assert q[z]==1 and M%2
        y = (hi-lo+(-c[z] if B[z] else c[z]))//2
        put(z,lo+y)
        put(u if B[z] else v,hi-y)
        skip = {lo+y,hi-y}
    else:
        skip = set()
        if lo*2<=M and M%2==0:
            put(u if q[u]%2 else v,M//2)
    assert q[u]%2==q[v]%2==0
    for x in range(lo,(M+1)//2):
        if x not in skip:
            a = u if q[u] else v
            put(a,x)
            put(a,M-x)
    assert not any(q)
    assert Counter(i for i,x in assigned)==Counter(dict(enumerate(leaves)))
    labels = list(F.values())+[x for i,x in assigned]
    diffs = [abs(F[i]-F[j]) for i,j in edges]+[abs(F[i]-x) for i,x in assigned]
    assert sorted(labels)==list(range(M+1))
    assert sorted(diffs)==list(range(1,M+1))
    return z is not None


def check():
    rng = Random(82)
    counts = Counter()
    for m in range(2,8):
        for parents in product(*(range(i) for i in range(2,m))):
            edges = [(0,1)]+[(i,p) for i,p in enumerate(parents,2)]
            minimum = [sum(i in e for e in edges)-1 for i in range(m)]
            minimum[:2] = [18*m]*2
            patterns = product(range(2),repeat=m) if m<=6 else [[rng.randrange(2) for _ in range(m)] for _ in range(8)]
            for bits in patterns:
                x = [a+b for a,b in zip(minimum,bits)]
                if (m+sum(x))%2==0 and {i for i in range(m) if (x[i]+sum(i in e for e in edges))%2==0}=={0,1}:
                    counts['forbidden']+=1
                    continue
                counts[build(edges,x)]+=1
    for _ in range(300):
        m = rng.randrange(8,70)
        edges = [(rng.randrange(i),i) for i in range(1,m)]
        x = [sum(i in e for e in edges)-1+rng.randrange(50) for i in range(m)]
        x[0]+=18*m
        x[1]+=18*m
        if not any((x[i]+sum(i in e for e in edges))%2==0 for i in range(2,m)):
            x[2]+=1
        counts[build(edges,x)]+=1
    print(counts)


if __name__=='__main__':
    check()
