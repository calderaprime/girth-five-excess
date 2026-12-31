"""Independent check of cert_K_E.json (standard library only, exact fractions; shares no code with generate.py).
Positivity by Bernstein coefficients with bisection; the minimum over the unknown traces by hand-derived breakpoints."""
import sys,json,glob
from fractions import Fraction as F
from math import comb,isqrt
MAXEDGES=[0,0,1,2,3,5,6,8,10,12,15]   # most edges of a graph of girth >= 5 on e points
def pmul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def padd(p,q):
    m=max(len(p),len(q));return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(m)]
def positive(p,a,b):
    # p(a+(b-a)t) in Bernstein form
    m=len(p)-1;q=[F(0)];lin=[a,b-a];pw=[F(1)]
    for co in p: q=padd(q,[co*x for x in pw]);pw=pmul(pw,lin)
    q+= [F(0)]*(m+1-len(q));B=[sum(F(comb(i,j),comb(m,j))*q[j] for j in range(i+1)) for i in range(m+1)]
    st=[(B,0)]
    while st:
        B,d=st.pop()
        if min(B)>0: continue
        if B[0]<=0 or B[-1]<=0 or d>40: return False
        L=[];R=[];c=B[:]
        while c: L.append(c[0]);R.append(c[-1]);c=[(c[i]+c[i+1])/2 for i in range(len(c)-1)]
        st+=[(L,d+1),(R[::-1],d+1)]
    return True
def bound(k,e,a,b,sign):
    c=4*k-3;n=k*k+e+1;deg=2*k+1
    ylo=F(isqrt((c-4*e)*10**16),10**8);yhi=F(isqrt((c+4*e)*10**16)+1,10**8);assert ylo*ylo<=c-4*e and yhi*yhi>=c+4*e and ylo>0
    U=[F(c,4),F(0),F(-1,4)]
    def comp(co):
        r=[F(0)];p=[F(1)]
        for x in co: r=padd(r,[x*t for t in p]);p=pmul(p,U)
        return r
    PA,PB=comp(a),pmul(comp(b),[F(0),F(1)])
    for s in(1,-1):
        if not positive(padd([F(sign*s)],[-x for x in padd(PA,[s*t for t in PB])]),ylo,yhi): return None
    # sums over the n-1 eigenvalues on the vectors orthogonal to 1
    base=a[0]*(n-1)+a[1]*(-e)+a[2]*(e*n-e**2)-a[3]*e**3-a[4]*e**4+b[0]*(n-deg)-b[1]*e*deg+b[2]*(e*n-e**2*deg)-b[3]*e**3*deg
    ct,cth,cph,cps=2*b[2],a[3]+b[3],a[4],2*b[3];tm=2*MAXEDGES[e]*n;s2=e*(e-1)*n;s3=e**3*n;p0=(2*e*e-e)*n
    best=None
    for th in {F(0),F(max(s2-tm,0)),F(s2),F(s3-p0)}:
        if not 0<=th<=min(s2,s3-p0): continue
        for t in(0,min(tm,s2-th)):
            for ph,ps in((p0,0),(s3-th,0),(p0,s3-th-p0)):
                v=base+ct*t+cth*th+cph*ph+cps*ps;best=v if best is None else min(best,v)
    return best
allok=True
for f in sorted(glob.glob(sys.argv[1]+'/cert_*_*.json'),key=lambda f:[int(x) for x in f[:-5].split('_')[-2:]]):
    d=json.load(open(f));k,e=d['k'],d['e'];n=k*k+1+e
    lo=bound(k,e,[F(x) for x in d['a1']],[F(x) for x in d['b1']],1);h=bound(k,e,[F(x) for x in d['a2']],[F(x) for x in d['b2']],-1)
    if lo is None or h is None: print(k,e,'FAILED positivity');allok=False;continue
    hi=-h;D=[x for x in range(int(lo)-2,int(hi)+3) if lo<=x<=hi and (x-(n-1))%2==0]
    print(f"k={k:2d} e={e} n={n}: {float(lo):.4f} <= D <= {float(hi):.4f} ->",'no graph' if not D else f'not excluded {D}',"(agrees)" if str(lo)==d['lo'] and str(hi)==d['hi'] else "(bounds differ from the file)")
