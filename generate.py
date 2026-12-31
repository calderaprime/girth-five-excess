"""Exact certificates with moments up to u^4. sigma = +1: lower bound for D, sigma = -1: upper bound.
Find F_s(u) = A(u) + s sqrt(c-4u) B(u), deg A <= 4, deg B <= 3, with F_s <= sigma*s for s = +-1 on [-e,e]; then sigma*D >= sum F, which is linear in
tau = tr(AQ^2), th = tr(Q^3), ph = tr(Q^4), ps = tr(AQ^3); minimise it exactly over the polytope of the proved inequalities (vertices)."""
import math,sys,itertools,json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import sympy as sp
EM={0:0,1:0,2:1,3:2,4:3,5:5,6:6,7:8,8:10,9:12,10:15}
y=sp.symbols('y')
def poly(k,e):
    n=k*k+1+e
    C=[(1,0,0,0),(-1,0,0,0),(0,1,0,0),(-1,-1,0,0),(0,0,1,0),(0,0,0,1),(0,-1,-1,-1)]
    d=[0,-2*EM[e]*n,0,-e*(e-1)*n,(2*e*e-e)*n,0,-e**3*n]
    return C,d
def verts(C,d):
    V=set()
    for S in itertools.combinations(range(len(C)),4):
        M=sp.Matrix([C[i] for i in S])
        if M.det()==0: continue
        v=tuple(Fr(int(x.p),int(x.q)) for x in M.LUsolve(sp.Matrix([d[i] for i in S])))
        if all(sum(a*b for a,b in zip(C[i],v))>=d[i] for i in range(len(C))): V.add(v)
    return V
def total(k,e,a,b,v):
    n=k*k+1+e;r=2*k+1;t,th,ph,ps=v
    return a[0]*(n-1)-a[1]*e+a[2]*(e*n-e*e)+a[3]*(th-e**3)+a[4]*(ph-e**4)+b[0]*(n-r)-b[1]*e*r+b[2]*(2*t+e*n-e*e*r)+b[3]*(2*ps+th-e**3*r)
def cert(k,e,sig,den=10**8,G=600):
    n=k*k+1+e;c=4*k-3;r=2*k+1
    x=np.cos(np.linspace(0,math.pi,G));u=e*x;l=np.sqrt(c-4*u);C,d=poly(k,e);m=len(C)
    rows=[];rhs=[]
    for s in(1,-1):
        rows+= [np.r_[x**0,0][:0] if False else np.r_[[1,t,t**2,t**3,t**4,s*q,s*q*t,s*q*t**2,s*q*t**3],np.zeros(m)] for t,q in zip(x,l)];rhs+=[sig*s]*G
    # scaled coefficients a_i' = a_i e^i
    con=[n-1,-1,(e*n-e*e)/e**2,-1,-1,n-r,-r,(e*n-e*e*r)/e**2,-r]
    # coefficients of (tau,th,ph,ps) in the total, in scaled variables; equality C^T w = g
    g=np.zeros((4,9));g[0,7]=2/e**2;g[1,3]=1/e**3;g[1,8]=1/e**3;g[2,4]=1/e**4;g[3,8]=2/e**3
    sc=n
    Aeq=np.hstack([g*sc,-np.array(C,float).T*sc/1.0]);obj=-np.r_[con,np.array(d,float)]
    res=linprog(obj/n,A_ub=np.array(rows),b_ub=rhs,A_eq=Aeq,b_eq=np.zeros(4),bounds=[(None,None)]*9+[(0,None)]*m,method='highs')
    assert res.status==0,res.message
    X=res.x
    a=[Fr(round(X[i]*den),den)/e**i for i in range(5)];b=[Fr(round(X[5+i]*den),den)/e**i for i in range(4)]
    uu=e*np.cos(np.linspace(0,math.pi,40001));ll=np.sqrt(c-4*uu);w=-1e9
    for s in(1,-1):
        F=sum(float(a[i])*uu**i for i in range(5))+s*ll*sum(float(b[i])*uu**i for i in range(4));w=max(w,float(np.max(F-sig*s)))
    a[0]-=Fr(math.ceil((w+3e-7)*den),den)
    U=(c-y**2)/4;R=lambda f:sp.Rational(f.numerator,f.denominator);ok=True
    lo=c-4*e;y0=sp.Rational(math.isqrt(lo*10**12),10**6);y1=sp.Rational(math.isqrt((c+4*e)*10**12)+1,10**6)
    for s in(1,-1):
        P=sp.Poly(sp.expand(sig*s-sum(R(a[i])*U**i for i in range(5))-s*y*sum(R(b[i])*U**i for i in range(4))),y)
        ok&=P.eval(y0)>0 and P.eval(y1)>0 and P.count_roots(y0,y1)==0
    return ok,min(total(k,e,a,b,v) for v in verts(C,d)),a,b
if __name__=="__main__":
    for t in sys.argv[1:]:
        k,e=map(int,t.split(','));n=k*k+1+e;p=(n-1)%2
        o1,lo,a1,b1=cert(k,e,1);o2,hi,a2,b2=cert(k,e,-1);hi=-hi
        cand=[D for D in range(math.ceil(lo),math.floor(hi)+1) if (D-p)%2==0]
        st='EXCLUDED (exact)' if o1 and o2 and not cand else f'open {cand}'
        print(f"k={k} e={e} n={n}: {float(lo):.4f} <= D <= {float(hi):.4f}, exact {bool(o1)},{bool(o2)}, D = {p} mod 2 -> {st}",flush=True)
        json.dump(dict(k=k,e=e,lo=str(lo),hi=str(hi),a1=list(map(str,a1)),b1=list(map(str,b1)),a2=list(map(str,a2)),b2=list(map(str,b2))),open(f'cert_{k}_{e}.json','w'))
