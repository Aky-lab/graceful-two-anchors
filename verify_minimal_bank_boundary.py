"""Exhaust increasing parent arrays with roots 0,1 and short surplus lists."""
from collections import Counter
from itertools import product


def check(parents):
    n = len(parents) + 2
    edges = [(0, 1)] + list(enumerate(parents, 2))
    children = [[] for _ in range(n)]
    for i, p in edges[1:]:
        children[p].append(i)
    queue = [0, 1]
    side = [0, 1]
    for p in parents:
        side.append(1-side[p])
    for p in queue:
        queue.extend(children[p])
    c = [0]*n
    for j, i in enumerate(queue[2:]):
        c[i] = 2*j+1
    T = max((c[i]+c[p] for i, p in edges))
    assert 2*T+2-n <= (7*n-22 if n >= 4 else n-2)
    quota = list(map(len, children))
    for i, p in edges[1:]:
        if p >= 2:
            quota[side[i]] += 2
    assert max(quota[:2]) <= 2*(n-2)
    spare = 2*T+2-n-sum(quota)
    assert spare >= 0 and spare % 2 == 0
    counts = Counter()
    for extra in range(4):
        M = 2*T+1+extra
        for x in range(spare+extra+1):
            y = spare+extra-x
            want = quota.copy()
            want[0] += x
            want[1] += y
            degrees = [len(kids)+1+w for kids,w in zip(children,want)]
            if M%2 and [i for i,d in enumerate(degrees) if d%2 == 0] == [0,1]:
                assert x%2 and y%2
                counts['excluded'] += 1
                continue
            labels = [M-r if s else r for r,s in zip(c,side)]
            leaves = []
            for i,p in edges[1:]:
                t = c[i]+c[p]
                leaves.append((p, t if side[i] else M-t))
                if p >= 2:
                    leaves.extend([(1,c[i]),(1,M-t)] if side[i]
                                  else [(0,M-c[i]),(0,t)])
            vacant = set(range(M+1))-set(labels)-{r for _,r in leaves}
            if M%2 == 0:
                leaves.append((0 if x%2 else 1,M//2))
            for j,r in enumerate(sorted(k for k in vacant if 2*k < M)):
                root = int(j >= x//2)
                leaves.extend([(root,r),(root,M-r)])
            assert Counter(i for i,_ in leaves) == Counter(dict(enumerate(want)))
            assert sorted(labels+[r for _,r in leaves]) == list(range(M+1))
            lengths = [abs(labels[i]-labels[p]) for i,p in edges]
            lengths.extend(abs(labels[i]-r) for i,r in leaves)
            assert sorted(lengths) == list(range(1,M+1))
            counts['success'] += 1
    return counts


if __name__ == '__main__':
    total = Counter()
    for size in range(2,9):
        for tree in product(*(range(i) for i in range(2,size))):
            total.update(check(tree))
    print(total)
