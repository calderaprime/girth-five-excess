import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic

/-!
# Regular graphs of girth five have unbounded excess

`G` is a `k`-regular graph of girth at least 5 on `n = k² + 1 + e` vertices and `4 k - 3 = s²`. Then
`12 e^(3/2) + 10 e ≥ s + 15` for `s ≥ 17` (`excess_bound`). So the excess `e` is unbounded (`excess_unbounded`), and it
is at least `(1 - o(1)) (k / 36)^(1/3)` for these degrees (`excess_growth`).

`A` is the adjacency matrix, `J` the all-ones matrix and `Q = J - A² - A + (k-1)`, the 0/1 matrix of the pairs at
distance more than 2. The proof counts the eigenvalues of `M = 2 A + 1 - γ J` with signs. The number `γ` is chosen
such that `M` has the eigenvalue `s` on the all-ones vector; then `M² = s² - 4 U` with `U = Q - (e/n) J`, and all
eigenvalues of `M` can be treated alike. Their signed count `D` is an integer, and the traces of `M`, `M U`, `M U²` and
`U²` confine it to a short interval.
-/

open Matrix Finset

namespace GirthFive

/-! ### One eigenvalue -/

theorem approx {y t : ℝ} (hy : 0 ≤ y) (h : t = 1 - y ^ 2) (ht : |t| ≤ 1 / 10) :
    |1 - y * (1 + t / 2 + 3 * t ^ 2 / 8)| ≤ 0.365 * |t| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have y9 : 9 / 10 ≤ y := by nlinarith
  have e1 : 1 - y * (1 + t / 2 + 3 * t ^ 2 / 8) = (1 - y) ^ 3 * ((8 + 9 * y + 3 * y ^ 2) / 8) := by
    rw [h]; ring
  have e2 : t = (1 - y) * (1 + y) := by rw [h]; ring
  have key : (8 + 9 * y + 3 * y ^ 2) / 8 ≤ 0.365 * (1 + y) ^ 3 := by
    obtain ⟨z, rfl⟩ : ∃ z, y = 9 / 10 + z := ⟨y - 9 / 10, by ring⟩
    have z0 : 0 ≤ z := by linarith
    nlinarith [pow_nonneg z0 2, pow_nonneg z0 3]
  rw [e1, abs_mul, abs_pow, e2, abs_mul, mul_pow, abs_of_nonneg (show 0 ≤ (8 + 9 * y + 3 * y ^ 2) / 8 by positivity),
    abs_of_nonneg (show 0 ≤ 1 + y by linarith)]
  calc |1 - y| ^ 3 * ((8 + 9 * y + 3 * y ^ 2) / 8) ≤ |1 - y| ^ 3 * (0.365 * (1 + y) ^ 3) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The sign of a real number, as an integer (`1` at `0`). -/
noncomputable def sg (m : ℝ) : ℤ := if 0 ≤ m then 1 else -1

theorem approx_sign {s m u e : ℝ} (hs : 0 < s) (hm : m ^ 2 = s ^ 2 - 4 * u) (hu : |u| ≤ e)
    (he : 40 * e ≤ s ^ 2) :
    |sg m * s - (m + 2 / s ^ 2 * (m * u) + 6 / s ^ 4 * (m * u ^ 2))| ≤ 23.36 * e / s ^ 5 * u ^ 2 := by
  have hs' := hs.ne'
  have g : ∃ σ : ℝ, (sg m : ℝ) = σ ∧ |σ| = 1 ∧ m = σ * |m| := by
    unfold sg
    split_ifs with c
    · exact ⟨1, by simp, by simp, by rw [abs_of_nonneg c]; ring⟩
    · exact ⟨-1, by simp, by simp, by rw [abs_of_neg (not_le.mp c)]; ring⟩
  obtain ⟨σ, h1, h2, h3⟩ := g
  have at4 : |4 * u / s ^ 2| = 4 * |u| / s ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos (by positivity : 0 < s ^ 2)]
  have ht : |4 * u / s ^ 2| ≤ 1 / 10 := by
    rw [at4, div_le_iff₀ (by positivity)]; linarith
  have a := approx (y := |m| / s) (t := 4 * u / s ^ 2) (by positivity)
    (by rw [div_pow, sq_abs, hm]; field_simp; ring) ht
  have split : sg m * s - (m + 2 / s ^ 2 * (m * u) + 6 / s ^ 4 * (m * u ^ 2)) =
      σ * s * (1 - |m| / s * (1 + 4 * u / s ^ 2 / 2 + 3 * (4 * u / s ^ 2) ^ 2 / 8)) := by
    rw [h1]
    have : m + 2 / s ^ 2 * (m * u) + 6 / s ^ 4 * (m * u ^ 2) =
        σ * |m| * (1 + 2 / s ^ 2 * u + 6 / s ^ 4 * u ^ 2) := by rw [← h3]; ring
    rw [this]
    field_simp
    ring
  rw [split, abs_mul, abs_mul, h2, abs_of_pos hs, one_mul]
  calc s * |1 - |m| / s * (1 + 4 * u / s ^ 2 / 2 + 3 * (4 * u / s ^ 2) ^ 2 / 8)|
      ≤ s * (0.365 * |4 * u / s ^ 2| ^ 3) := mul_le_mul_of_nonneg_left a hs.le
    _ = 23.36 / s ^ 5 * u ^ 2 * |u| := by
        rw [at4, ← sq_abs u]; field_simp; ring
    _ ≤ 23.36 / s ^ 5 * u ^ 2 * e := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-! ### The signed count, for matrices -/

section Matrices

variable {V : Type*} [Fintype V]

/-- The all-ones matrix. -/
def J (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ => 1

theorem J_mul_J : J V * J V = (Fintype.card V : ℝ) • J V := by
  ext x y; simp [J, Matrix.mul_apply]

theorem trace_J : (J V).trace = Fintype.card V := by
  simp [J, Matrix.trace]

variable [DecidableEq V]

open Polynomial in
/-- The trace of `p(M)` for a real symmetric matrix `M`. -/
theorem trace_aeval {M : Matrix V V ℝ} (hM : M.IsHermitian) (p : ℝ[X]) :
    (aeval M p).trace = ∑ i, p.eval (hM.eigenvalues i) := by
  have diag : ∀ v : V → ℝ, aeval (diagonal v) p = diagonal fun i => p.eval (v i) := by
    intro v
    have : diagonal v = diagonalAlgHom ℝ v := rfl
    rw [this, aeval_algHom_apply, aeval_pi_apply]
    rfl
  have conj : aeval M p = (Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary)
      (diagonal fun i => p.eval (hM.eigenvalues i)) := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [aeval_algHom_apply, diag]
    rfl
  rw [conj, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← Matrix.mul_assoc]
  simp

/-- What the proof uses about `A` and `Q`. -/
structure Data (A Q : Matrix V V ℝ) (n k e : ℝ) : Prop where
  card : n = Fintype.card V
  pos : 0 < n
  order : n = k ^ 2 + 1 + e
  e0 : 0 ≤ e
  symmA : A.IsHermitian
  symmQ : Q.IsHermitian
  square : A * A + A = (k - 1) • (1 : Matrix V V ℝ) + J V - Q
  AJ : A * J V = k • J V
  JA : J V * A = k • J V
  QJ : Q * J V = e • J V
  JQ : J V * Q = e • J V
  nonneg : ∀ x y, 0 ≤ Q x y
  trA : A.trace = 0
  trQ : Q.trace = 0
  trAQ : (A * Q).trace = 0
  trQQ : (Q * Q).trace = e * n

theorem signed_count {A Q : Matrix V V ℝ} {n k e s : ℝ} (h : Data A Q n k e) (hs : 0 < s)
    (hk : s ^ 2 = 4 * k - 3) (he : 40 * e ≤ s ^ 2) :
    ∃ D : ℤ, |D * s - (n - (2 * k + 1) + s + 2 / s ^ 2 * (-(e * (2 * k + 1))) +
      6 / s ^ 4 * (2 * (A * (Q * Q)).trace + e * n - e ^ 2 * (2 * k + 1)))| ≤
        23.36 * e / s ^ 5 * (e * n - e ^ 2) := by
  have n0 := h.pos.ne'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ * n = 2 * k + 1 - s := ⟨(2 * k + 1 - s) / n, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * n = e := ⟨e / n, by field_simp⟩
  have jj : J V * J V = n • J V := by rw [J_mul_J, h.card]
  have tj : (J V).trace = n := by rw [trace_J, h.card]
  have t1 : (1 : Matrix V V ℝ).trace = n := by rw [trace_one, h.card]
  have hJ : (J V).IsHermitian := by ext x y; simp [J]
  set M : Matrix V V ℝ := (2 : ℝ) • A + 1 - γ • J V with hMdef
  set U : Matrix V V ℝ := Q - β • J V with hUdef
  have hM : M.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hMdef]
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_one, star_trivial,
      h.symmA.eq, hJ.eq]
  -- the square of `M`
  have AA : A * A = (k - 1) • (1 : Matrix V V ℝ) + J V - Q - A := by rw [← h.square]; abel
  have MM : M * M = s ^ 2 • (1 : Matrix V V ℝ) - (4 : ℝ) • U := by
    have expand : M * M = (4 : ℝ) • (A * A) + (4 : ℝ) • A + 1 - (4 * γ * k + 2 * γ - γ * (γ * n)) • J V := by
      rw [hMdef]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, h.AJ, h.JA, jj]
      module
    have c : 4 - (4 * γ * k + 2 * γ - γ * (γ * n)) = 4 * β := by
      have : (4 - (4 * γ * k + 2 * γ - γ * (γ * n))) * n = 4 * β * n := by
        have e1 : (4 - (4 * γ * k + 2 * γ - γ * (γ * n))) * n =
            4 * n - (γ * n) * (4 * k + 2) + (γ * n) ^ 2 := by ring
        rw [e1, hγ, mul_assoc, hβ]
        linear_combination 4 * h.order + hk
      exact mul_right_cancel₀ n0 this
    rw [expand, AA, hUdef, hk, show 4 * γ * k + 2 * γ - γ * (γ * n) = 4 - 4 * β by linarith]
    module
  have JU : J V * U = 0 := by
    rw [hUdef, Matrix.mul_sub, Matrix.mul_smul, h.JQ, jj, smul_smul, hβ, sub_self]
  have UU : U * U = Q * Q - (β * e) • J V := by
    rw [hUdef, Matrix.sub_mul, Matrix.smul_mul, ← hUdef, JU, smul_zero, sub_zero, hUdef, Matrix.mul_sub,
      Matrix.mul_smul, h.QJ, smul_smul]
  -- the traces
  have tM : M.trace = n - (2 * k + 1) + s := by
    rw [hMdef, trace_sub, trace_add, trace_smul, trace_smul, h.trA, t1, tj, smul_eq_mul, smul_eq_mul, hγ]; ring
  have MX : ∀ X : Matrix V V ℝ, J V * X = 0 → M * X = (2 : ℝ) • (A * X) + X := fun X hX => by
    rw [hMdef, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hX, smul_zero, sub_zero,
      Matrix.one_mul]
  have tMU : (M * U).trace = -(e * (2 * k + 1)) := by
    rw [MX U JU, hUdef, Matrix.mul_sub, Matrix.mul_smul, h.AJ]
    simp only [trace_add, trace_sub, trace_smul, h.trAQ, h.trQ, tj, smul_eq_mul]
    linear_combination (-(2 * k) - 1) * hβ
  have tMUU : (M * (U * U)).trace = 2 * (A * (Q * Q)).trace + e * n - e ^ 2 * (2 * k + 1) := by
    rw [MX (U * U) (by rw [← Matrix.mul_assoc, JU, Matrix.zero_mul]), UU, Matrix.mul_sub, Matrix.mul_smul, h.AJ]
    simp only [trace_add, trace_sub, trace_smul, h.trQQ, tj, smul_eq_mul]
    linear_combination (-(2 * k * e) - e) * hβ
  have tUU : (U * U).trace = e * n - e ^ 2 := by
    rw [UU, trace_sub, trace_smul, h.trQQ, tj, smul_eq_mul]
    linear_combination -e * hβ
  -- the eigenvalues
  set m := hM.eigenvalues with hm
  set u : V → ℝ := fun i => (s ^ 2 - m i ^ 2) / 4 with hu
  have bound : ∀ i, |u i| ≤ e := by
    intro i
    set v : V → ℝ := ⇑(hM.eigenvectorBasis i) with hv
    have ev : M *ᵥ v = m i • v := hM.mulVec_eigenvectorBasis i
    have ev2 : U *ᵥ v = u i • v := by
      have U4 : U = (1 / 4 : ℝ) • (s ^ 2 • (1 : Matrix V V ℝ) - M * M) := by rw [MM]; module
      rw [U4, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ev, mulVec_smul, ev, hu]
      module
    by_cases z : u i = 0
    · rw [z, abs_zero]; exact h.e0
    have jv : J V *ᵥ v = 0 := by
      have : J V *ᵥ (U *ᵥ v) = 0 := by rw [mulVec_mulVec, JU, zero_mulVec]
      rw [ev2, mulVec_smul] at this
      exact (smul_eq_zero.mp this).resolve_left z
    have qv : Q *ᵥ v = u i • v := by
      rw [← ev2, hUdef, sub_mulVec, smul_mulVec, jv, smul_zero, sub_zero]
    have v0 : v ≠ 0 := by
      intro c
      exact hM.eigenvectorBasis.orthonormal.ne_zero i (by ext x; exact congrFun c x)
    obtain ⟨x0, hx0⟩ := Function.ne_iff.mp v0
    obtain ⟨x, -, hx⟩ := exists_max_image univ (fun x => |v x|) ⟨x0, mem_univ _⟩
    have px : 0 < |v x| := lt_of_lt_of_le (abs_pos.mpr hx0) (hx x0 (mem_univ _))
    have row : ∑ y, Q x y = e := by
      have := congrFun (congrFun h.QJ x) x
      simpa [J, Matrix.mul_apply] using this
    have eq := congrFun qv x
    have le : |u i| * |v x| ≤ e * |v x| := by
      calc |u i| * |v x| = |∑ y, Q x y * v y| := by
            rw [← abs_mul]; congr 1; simpa [mulVec, dotProduct] using eq.symm
        _ ≤ ∑ y, |Q x y * v y| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, Q x y * |v x| := sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (h.nonneg x y)]
            exact mul_le_mul_of_nonneg_left (hx y (mem_univ _)) (h.nonneg x y)
        _ = e * |v x| := by rw [← sum_mul, row]
    exact le_of_mul_le_mul_right le px
  -- sums over the eigenvalues
  have S := trace_aeval hM
  have aU : Polynomial.aeval M (Polynomial.C (1 / 4 : ℝ) * (Polynomial.C (s ^ 2) - Polynomial.X ^ 2)) = U := by
    simp only [map_mul, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [pow_two M, MM, Matrix.smul_mul, Matrix.one_mul]
    module
  set pU : Polynomial ℝ := Polynomial.C (1 / 4 : ℝ) * (Polynomial.C (s ^ 2) - Polynomial.X ^ 2) with hpU
  have eU : ∀ x, pU.eval x = (s ^ 2 - x ^ 2) / 4 := fun x => by simp [hpU]; ring
  have s1 : ∑ i, m i = n - (2 * k + 1) + s := by
    have := S Polynomial.X
    simp only [Polynomial.aeval_X, Polynomial.eval_X] at this
    rw [← this, tM]
  have s2 : ∑ i, m i * u i = -(e * (2 * k + 1)) := by
    have := S (Polynomial.X * pU)
    simp only [map_mul, Polynomial.aeval_X, aU, Polynomial.eval_mul, Polynomial.eval_X, eU] at this
    rw [← tMU, this]
  have s3 : ∑ i, m i * u i ^ 2 = 2 * (A * (Q * Q)).trace + e * n - e ^ 2 * (2 * k + 1) := by
    have := S (Polynomial.X * pU ^ 2)
    simp only [map_mul, map_pow, Polynomial.aeval_X, aU, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      eU] at this
    rw [← tMUU, ← pow_two, this]
  have s4 : ∑ i, u i ^ 2 = e * n - e ^ 2 := by
    have := S (pU ^ 2)
    simp only [map_pow, aU, Polynomial.eval_pow, eU] at this
    rw [← tUU, ← pow_two, this]
  refine ⟨∑ i, sg (m i), ?_⟩
  rw [← s1, ← s2, ← s3, ← s4]
  push_cast
  rw [sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact approx_sign hs (by simp only [hu]; ring) (bound i) he

end Matrices

/-! ### The graph -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_triangle (hg : 5 ≤ G.egirth) {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  have cyc : (SimpleGraph.Walk.cons ab (.cons bc (.cons ca .nil))).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    simp [SimpleGraph.Walk.isTrail_def, ab.ne, ab.ne', bc.ne, ca.ne, ca.ne']
  have := SimpleGraph.le_egirth.mp hg a _ cyc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  exact absurd this (by decide)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_square (hg : 5 ≤ G.egirth) {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  have cyc : (SimpleGraph.Walk.cons ab (.cons bc (.cons cd (.cons da .nil)))).IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    simp [SimpleGraph.Walk.isTrail_def, ab.ne, ab.ne', bc.ne, cd.ne, da.ne, da.ne', ac, ac.symm, bd]
  have := SimpleGraph.le_egirth.mp hg a _ cyc
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
  exact absurd this (by decide)

local notation "A" => G.adjMatrix ℝ

variable (G k) in
/-- The matrix of the pairs at distance more than 2 (`far_cases`). -/
def far : Matrix V V ℝ := J V - A * A - A + ((k : ℝ) - 1) • (1 : Matrix V V ℝ)

omit [Fintype V] [DecidableEq V] in
theorem adj_nonneg (x y : V) : 0 ≤ A x y := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem adj_symm (x y : V) : A x y = A y x := by
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm x y]

omit [DecidableEq V] in
/-- The number of common neighbours. -/
theorem sq_apply (x y : V) : (A * A) x y = #{z | G.Adj x z ∧ G.Adj z y} := by
  rw [Matrix.mul_apply, card_filter]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj z y <;> simp [h1, h2]

theorem far_self (hr : G.IsRegularOfDegree k) (x : V) : far G k x x = 0 := by
  simp only [far, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, J, Matrix.of_apply,
    SimpleGraph.adjMatrix_mul_self_apply_self, hr x, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false,
    smul_eq_mul]
  ring

theorem far_ne {x y : V} (h : x ≠ y) : far G k x y = 1 - (A * A) x y - A x y := by
  simp [far, J, Matrix.one_apply_ne h]

/-- Entries are 0 or 1, and 0 at edges. -/
theorem far_cases (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) (x y : V) :
    far G k x y = 0 ∨ (far G k x y = 1 ∧ A x y = 0) := by
  rcases eq_or_ne x y with rfl | h
  · exact Or.inl (far_self hr x)
  rw [far_ne h, sq_apply]
  by_cases a : G.Adj x y
  · left
    have : #{z | G.Adj x z ∧ G.Adj z y} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro z - ⟨h1, h2⟩
      exact no_triangle hg h1 h2 a.symm
    rw [this]; simp [SimpleGraph.adjMatrix_apply, a]
  · have le : #{z | G.Adj x z ∧ G.Adj z y} ≤ 1 := by
      rw [card_le_one]
      intro z hz w hw
      simp only [mem_filter, mem_univ, true_and] at hz hw
      by_contra c
      exact no_square hg hz.1 hz.2 hw.2.symm hw.1.symm h c
    have a0 : A x y = 0 := by simp [SimpleGraph.adjMatrix_apply, a]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with c | c
    · right; rw [c, a0]; norm_num
    · left; rw [c, a0]; norm_num

theorem far_symm (x y : V) : far G k x y = far G k y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [far_ne h, far_ne h.symm, adj_symm x y]
  congr 2
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_congr rfl fun z _ => by rw [adj_symm x z, adj_symm z y, mul_comm]

theorem far_nonneg (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) (x y : V) : 0 ≤ far G k x y := by
  rcases far_cases hr hg x y with h | ⟨h, -⟩ <;> rw [h]; norm_num

theorem far_sq (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) (x y : V) :
    far G k x y * far G k x y = far G k x y := by
  rcases far_cases hr hg x y with h | ⟨h, -⟩ <;> rw [h] <;> norm_num

theorem adj_far (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) (x y : V) : A x y * far G k x y = 0 := by
  rcases far_cases hr hg x y with h | ⟨-, h⟩ <;> rw [h] <;> simp

omit [DecidableEq V] in
theorem A_J (hr : G.IsRegularOfDegree k) : A * J V = (k : ℝ) • J V := by
  ext x y
  simp only [J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [sum_boole, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree, hr x]

omit [DecidableEq V] in
theorem J_A (hr : G.IsRegularOfDegree k) : J V * A = (k : ℝ) • J V := by
  ext x y
  simp only [J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, one_mul, mul_one, Matrix.smul_apply,
    smul_eq_mul, G.adj_comm _ y]
  rw [sum_boole, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree, hr y]

theorem far_J (hr : G.IsRegularOfDegree k) :
    far G k * J V = ((Fintype.card V : ℝ) - k ^ 2 - 1) • J V := by
  have jj : J V * J V = (Fintype.card V : ℝ) • J V := by ext x y; simp [J, Matrix.mul_apply]
  rw [far, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, A_J hr, Matrix.mul_smul, A_J hr, jj,
    Matrix.smul_mul, Matrix.one_mul]
  module

theorem far_row (hr : G.IsRegularOfDegree k) (x : V) : ∑ y, far G k x y = (Fintype.card V : ℝ) - k ^ 2 - 1 := by
  have := congrFun (congrFun (far_J hr) x) x
  simpa [J, Matrix.mul_apply] using this

/-- `(∑ f)² ≤ e³` for the number of ordered edges among the `e` vertices far from `v`. -/
theorem far_edges (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) {e : ℝ}
    (he : (Fintype.card V : ℝ) - k ^ 2 - 1 = e) (v : V) :
    (∑ x, far G k v x * ∑ y, A x y * far G k v y) ^ 2 ≤ e ^ 3 := by
  set q : V → ℝ := fun x => far G k v x with hq
  set f : V → ℝ := fun x => ∑ y, A x y * q y with hf
  have q0 : ∀ x, 0 ≤ q x := fun x => far_nonneg hr hg v x
  have qq : ∀ x, q x * q x = q x := fun x => far_sq hr hg v x
  have sq : ∑ x, q x = e := by rw [← he]; exact far_row hr v
  have e0 : 0 ≤ e := by rw [← sq]; exact sum_nonneg fun x _ => q0 x
  -- `∑_y A x y q y f y ≤ e` for `x` far from `v`
  have each : ∀ x, q x * ∑ y, A x y * q y * f y ≤ q x * e := by
    intro x
    rcases far_cases hr hg v x with c | ⟨c, -⟩
    · simp only [hq, c, zero_mul]; exact le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (q0 x)
    have s1 : ∑ y, A x y * q y * f y = ∑ z, q z * ∑ y, A x y * A y z * q y := by
      simp only [hf, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    have q1 : ∀ y, q y ≤ 1 := fun y => by
      rcases far_cases hr hg v y with c | ⟨c, -⟩ <;> simp only [hq, c] <;> norm_num
    have s2 : ∀ z, q z * ∑ y, A x y * A y z * q y ≤ q z * (1 - A x z) + if z = x then f x - 1 else 0 := by
      intro z
      rcases eq_or_ne z x with rfl | hz
      · have qx : q z = 1 := c
        rw [ite_eq_left rfl, qx]
        have : ∑ y, A z y * A y z * q y = f z := sum_congr rfl fun y _ => by
          rw [adj_symm y z]
          simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
        rw [this]
        simp [SimpleGraph.adjMatrix_apply]
      · rw [ite_eq_right hz, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ (q0 z)
        have := far_nonneg hr hg x z
        rw [far_ne hz.symm, Matrix.mul_apply] at this
        refine le_trans (sum_le_sum fun y _ => ?_) (by linarith : ∑ y, A x y * A y z ≤ 1 - A x z)
        exact mul_le_of_le_one_right (mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)) (q1 y)
    rw [s1]
    refine (sum_le_sum fun z _ => s2 z).trans ?_
    rw [sum_add_distrib, sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
    have : ∑ z, q z * (1 - A x z) = e - f x := by
      rw [← sq, hf, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [this]; linarith
  have two : ∑ x, q x * f x ^ 2 ≤ e * e := by
    have swap : ∑ x, q x * f x ^ 2 = ∑ x, q x * ∑ y, A x y * q y * f y := by
      have l : ∀ y, q y * f y ^ 2 = ∑ x, q y * f y * (A y x * q x) := fun y => by
        rw [← mul_sum]; simp only [hf]; ring
      simp only [l, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_symm y x]; ring
    rw [swap]
    refine (sum_le_sum fun x _ => each x).trans (le_of_eq ?_)
    rw [← sum_mul, sq]
  have cs := sum_mul_sq_le_sq_mul_sq univ q (fun x => q x * f x)
  have c1 : ∑ x, q x * (q x * f x) = ∑ x, q x * f x := sum_congr rfl fun x _ => by rw [← mul_assoc, qq]
  have c2 : ∑ x, q x ^ 2 = e := by rw [← sq]; exact sum_congr rfl fun x _ => by rw [pow_two, qq]
  have c3 : ∑ x, (q x * f x) ^ 2 = ∑ x, q x * f x ^ 2 := sum_congr rfl fun x _ => by rw [mul_pow, pow_two (q x), qq]
  rw [c1, c2, c3] at cs
  calc _ ≤ e * ∑ x, q x * f x ^ 2 := cs
    _ ≤ e * (e * e) := mul_le_mul_of_nonneg_left two e0
    _ = e ^ 3 := by ring

theorem tau_eq : (A * (far G k * far G k)).trace = ∑ v, ∑ x, far G k v x * ∑ y, A x y * far G k v y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_sum]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [far_symm y v]; ring

end Graph
/-! ### Arithmetic -/

theorem main_identity {S k n e T D h : ℝ} (S0 : S ≠ 0) (hk : k = (S ^ 2 + 3) / 4) (hn : n = k ^ 2 + 1 + e)
    (hh : h = 6 * (1 / S) ^ 2 + 25 * (1 / S) ^ 4 + 16 * e * (1 / S) ^ 4) :
    S * (16 * D - 16 - S ^ 3 + 2 * S) - (-15 - (80 * (1 / S) ^ 2 + 48 * (e * (1 / S)) * (1 / S) +
      240 * (e * (1 / S)) * (1 / S) ^ 3) * e + 6 * (1 + h) * (T + e)) =
    16 * (D * S - (n - (2 * k + 1) + S + 2 / S ^ 2 * (-(e * (2 * k + 1))) +
      6 / S ^ 4 * (n * T + e * n - e ^ 2 * (2 * k + 1)))) := by
  subst hh hn hk
  field_simp
  ring

theorem arith {s : ℕ} {k n e w T : ℝ} {D : ℤ} (hs : 17 ≤ s) (odd : Odd s) (hk : (s : ℝ) ^ 2 = 4 * k - 3)
    (hn : n = k ^ 2 + 1 + e) (he : e = 0 ∨ 1 ≤ e) (hw : e ≤ w) (w0 : e = 0 → w = 0) (T0 : 0 ≤ T) (Tw : T ≤ 2 * w)
    (small : 12 * w + 10 * e < s + 15)
    (hD : |D * (s : ℝ) - (n - (2 * k + 1) + s + 2 / (s : ℝ) ^ 2 * (-(e * (2 * k + 1))) +
      6 / (s : ℝ) ^ 4 * (n * T + e * n - e ^ 2 * (2 * k + 1)))| ≤ 23.36 * e / (s : ℝ) ^ 5 * (e * n - e ^ 2)) :
    False := by
  have s17 : (17 : ℝ) ≤ s := by exact_mod_cast hs
  have e0 : 0 ≤ e := by rcases he with h | h <;> linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 16 * D - 16 - (s : ℤ) ^ 3 + 2 * s := ⟨_, rfl⟩
  have Nodd : Odd N := by
    have o : Odd (s : ℤ) := by exact_mod_cast odd
    obtain ⟨j, hj⟩ := o.pow (n := 3)
    exact ⟨8 * D - 9 - j + s, by rw [hN, hj]; ring⟩
  have hNr : (N : ℝ) = 16 * D - 16 - (s : ℝ) ^ 3 + 2 * s := by rw [hN]; push_cast; ring
  set S : ℝ := (s : ℝ) with hS
  have S0 : S ≠ 0 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * S = 1 := ⟨1 / S, by field_simp⟩
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; norm_num) (by linarith : (0 : ℝ) ≤ S)
  have a17 : 17 * a ≤ 1 := by nlinarith
  -- `x = e / s`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = e * a := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : 22 * x ≤ 1 + 15 * a := by
    have : (22 * e) * a ≤ (S + 15) * a := mul_le_mul_of_nonneg_right (by linarith) a0.le
    nlinarith
  have x2 : 187 * x ≤ 16 := by linarith
  -- `h`
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 6 * a ^ 2 + 25 * a ^ 4 + 16 * e * a ^ 4 := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have a2 : a ^ 2 ≤ 1 / 289 := by nlinarith
  have a3 : a ^ 3 ≤ 1 / 4913 := by nlinarith [mul_nonneg a0.le (sub_nonneg.mpr a2)]
  have a4 : a ^ 4 ≤ 1 / 83521 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr a2)]
  have h1 : h * (S + 15) ≤ 0.7 := by
    have eq : h * (S + 15) = 6 * a + 90 * a ^ 2 + 25 * a ^ 3 + 375 * a ^ 4 + 16 * (x * a ^ 2) + 240 * (x * a ^ 3) := by
      rw [hh, hx]
      linear_combination (6 * a + 25 * a ^ 3 + 16 * e * a ^ 3) * ha
    have x3 : x * a ^ 2 ≤ 16 / 187 * (1 / 289) :=
      mul_le_mul (by linarith) a2 (by positivity) (by norm_num)
    have x4 : x * a ^ 3 ≤ 16 / 187 * (1 / 4913) :=
      mul_le_mul (by linarith) a3 (by positivity) (by norm_num)
    rw [eq]; linarith
  have hn' : 16 * n = (1 + h) * S ^ 4 := by
    have k' : k = (S ^ 2 + 3) / 4 := by linarith
    have as : a ^ 4 * S ^ 4 = 1 := by rw [← mul_pow, ha, one_pow]
    have as2 : a ^ 2 * S ^ 4 = S ^ 2 := by
      have : a ^ 2 * S ^ 4 = (a * S) ^ 2 * S ^ 2 := by ring
      rw [this, ha]; ring
    rw [hn, k', hh]
    linear_combination (-25 - 16 * e) * as - 6 * as2
  have inv : ∀ j : ℕ, 1 / S ^ j = a ^ j := fun j => by
    rw [one_div, ← inv_pow]; congr 1; exact (eq_inv_of_mul_eq_one_left ha).symm
  -- the main formula
  have main : |S * N - (-15 - (80 * a ^ 2 + 48 * x * a + 240 * x * a ^ 3) * e + 6 * (1 + h) * (T + e))| ≤
      (1 + h) * (23.36 * x) * e := by
    have as1 : a = 1 / S := by field_simp; exact ha
    have r1 := main_identity (D := D) (T := T) S0 (by linarith : k = (S ^ 2 + 3) / 4) hn (by rw [← as1])
    rw [← as1, ← hx, ← hNr, ← hh] at r1
    have r2 : 16 * (23.36 * e / S ^ 5 * (e * n - e ^ 2)) ≤ (1 + h) * (23.36 * x) * e := by
      have q : 16 * (23.36 * e / S ^ 5 * (e * n)) = (1 + h) * (23.36 * x) * e := by
        have n1 : n = (1 + h) * S ^ 4 / 16 := by linarith
        rw [n1, hx, ← pow_one a, ← inv 1]; field_simp
      have : 0 ≤ 23.36 * e / S ^ 5 * e ^ 2 := by positivity
      rw [← q]; linarith
    rw [r1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact (mul_le_mul_of_nonneg_left hD (by norm_num)).trans r2
  obtain ⟨m1, m2⟩ := abs_le.mp main
  have small1 : (80 * a ^ 2 + 48 * x * a + 240 * x * a ^ 3) * e ≤ 0.6 * e := by
    refine mul_le_mul_of_nonneg_right ?_ e0
    have x3 : x * a ≤ 16 / 187 * (1 / 17) := mul_le_mul (by linarith) (by linarith) a0.le (by norm_num)
    have x4 : x * a ^ 3 ≤ 16 / 187 * (1 / 4913) := mul_le_mul (by linarith) a3 (by positivity) (by norm_num)
    have x5 : 80 * a ^ 2 + 48 * x * a + 240 * x * a ^ 3 = 80 * a ^ 2 + 48 * (x * a) + 240 * (x * a ^ 3) := by ring
    rw [x5]; linarith
  have small2 : (1 + h) * (23.36 * x) * e ≤ (1 + h) * 2 * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) e0
  have he0 : 0 ≤ h * e := mul_nonneg h0 e0
  have hT0 : 0 ≤ h * T := mul_nonneg h0 T0
  have p0 : 0 ≤ (80 * a ^ 2 + 48 * x * a + 240 * x * a ^ 3) * e := by positivity
  generalize (80 * a ^ 2 + 48 * x * a + 240 * x * a ^ 3) * e = c at m1 m2 small1 p0
  generalize (1 + h) * (23.36 * x) * e = c' at m1 m2 small2
  rcases le_or_gt N 0 with neg | pos
  · have : N ≤ -1 := by
      rcases Nodd with ⟨j, hj⟩; omega
    have : (N : ℝ) ≤ -1 := by exact_mod_cast this
    have : S * N ≤ S * (-1) := mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  · have : (1 : ℝ) ≤ N := by exact_mod_cast pos
    have low : S * 1 ≤ S * N := mul_le_mul_of_nonneg_left this (by linarith)
    have hTw : h * T ≤ h * (2 * w) := mul_le_mul_of_nonneg_left Tw h0
    have hsum : h * (12 * w + 8 * e) ≤ h * (S + 15) := mul_le_mul_of_nonneg_left (by linarith) h0
    have up : S * N ≤ -15 + 12 * w + 8 * e + 0.7 := by linarith
    rcases he with z | z
    · rw [z, w0 z] at up; linarith
    · linarith
/-! ### The theorems -/

/-- Squares are compared like nonnegative numbers. -/
theorem le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := le_of_abs_le (abs_le_of_sq_le_sq h hb)

section Main

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k e : ℕ}

theorem data [DecidableEq V] [Nonempty V] (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth)
    (hn : Fintype.card V = k ^ 2 + 1 + e) :
    Data (G.adjMatrix ℝ) (far G k) (Fintype.card V) k e := by
  have en : (Fintype.card V : ℝ) - k ^ 2 - 1 = e := by rw [hn]; push_cast; ring
  have symmQ : (far G k).IsHermitian := by
    ext x y; rw [conjTranspose_apply, star_trivial, far_symm]
  have QJ : far G k * J V = (e : ℝ) • J V := by rw [far_J hr, en]
  refine ⟨rfl, by exact_mod_cast Fintype.card_pos, by rw [hn]; push_cast; ring, by positivity, ?_, symmQ, ?_, A_J hr,
    J_A hr, QJ, ?_, far_nonneg hr hg, G.trace_adjMatrix ℝ, ?_, ?_, ?_⟩
  · ext x y; rw [conjTranspose_apply, star_trivial, adj_symm]
  · rw [far]; abel
  · have := congrArg conjTranspose QJ
    have hJ : (J V)ᴴ = J V := by ext x y; simp [J]
    rwa [conjTranspose_mul, symmQ.eq, hJ, conjTranspose_smul, hJ, star_trivial] at this
  · simp [Matrix.trace, far_self hr]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => by rw [far_symm y x, adj_far hr hg]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [sum_congr rfl (g := fun _ => (e : ℝ)) fun x _ => ?_, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    rw [← en, ← far_row hr x]
    exact sum_congr rfl fun y _ => by rw [far_symm y x, far_sq hr hg]

/-- `e^(3/2)`, squared. -/
theorem rpow_sq (e : ℕ) : ((e : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (e : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg e), ← Real.rpow_natCast]
  norm_num

/-- **Theorem 1.** Let `s ≥ 17` be odd and `4 k = s² + 3`. A `k`-regular graph of girth at least 5 with
`k² + 1 + e` vertices satisfies `s + 15 ≤ 12 e^(3/2) + 10 e`. -/
theorem excess_bound {s : ℕ} (hs : 17 ≤ s) (odd : Odd s) (hk : 4 * k = s ^ 2 + 3) (hr : G.IsRegularOfDegree k)
    (hg : 5 ≤ G.egirth) (hn : Fintype.card V = k ^ 2 + 1 + e) :
    (s : ℝ) + 15 ≤ 12 * (e : ℝ) ^ (3 / 2 : ℝ) + 10 * e := by
  classical
  by_contra! small
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h := data hr hg hn
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  set w : ℝ := (e : ℝ) ^ (3 / 2 : ℝ) with hw
  have w0 : 0 ≤ w := by positivity
  have hk' : (s : ℝ) ^ 2 = 4 * k - 3 := by
    have : (4 * k : ℝ) = s ^ 2 + 3 := by exact_mod_cast hk
    linarith
  have he : (e : ℝ) = 0 ∨ 1 ≤ (e : ℝ) := by
    rcases Nat.eq_zero_or_pos e with z | z
    · left; exact_mod_cast z
    · right; exact_mod_cast z
  have ew : (e : ℝ) ≤ w := by
    rcases he with z | z
    · rw [z]; exact w0
    · calc (e : ℝ) = (e : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ w := Real.rpow_le_rpow_of_exponent_le z (by norm_num)
  have ez : (e : ℝ) = 0 → w = 0 := fun z => by rw [hw, z]; exact Real.zero_rpow (by norm_num)
  -- `τ`
  set τ := (G.adjMatrix ℝ * (far G k * far G k)).trace with hτ
  have en : n - k ^ 2 - 1 = e := by rw [hnn, hn]; push_cast; ring
  have τ0 : 0 ≤ τ := by
    rw [hτ, tau_eq]
    exact sum_nonneg fun v _ => sum_nonneg fun x _ => mul_nonneg (far_nonneg hr hg v x)
      (sum_nonneg fun y _ => mul_nonneg (adj_nonneg x y) (far_nonneg hr hg v y))
  have τ1 : τ ≤ n * w := by
    rw [hτ, tau_eq]
    refine (sum_le_sum fun v _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
    refine le_of_sq_le_sq ?_ w0
    rw [rpow_sq]
    exact far_edges hr hg en v
  have s0 : (17 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨D, hD⟩ := signed_count h (s := s) (by linarith) hk' (by nlinarith)
  have n0 := h.pos
  have T : n * (2 * τ / n) = 2 * τ := by field_simp
  rw [← T] at hD
  exact arith hs odd hk' h.order he ew ez (by positivity) (by rw [div_le_iff₀ n0]; linarith) small hD

/-- The Moore bound for girth 5. -/
theorem moore_bound [Nonempty V] (hr : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth) :
    k ^ 2 + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have := sum_nonneg fun y (_ : y ∈ univ) => far_nonneg (G := G) hr hg x y
  rw [far_row hr x] at this
  have : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ Fintype.card V := by push_cast; linarith
  exact_mod_cast this

end Main

theorem nonempty_of_egirth {V : Type*} {G : SimpleGraph V} (hg : G.egirth = 5) : Nonempty V := by
  by_contra c
  rw [not_nonempty_iff] at c
  have : (6 : ℕ∞) ≤ G.egirth := SimpleGraph.le_egirth.mpr fun a => (c.false a).elim
  rw [hg] at this
  exact absurd this (by decide)

/-- **The excess is unbounded.** For every `E` there are arbitrarily large degrees `k` such that every `k`-regular
graph of girth 5 has at least `k² + 1 + E` vertices. -/
theorem excess_unbounded (E K : ℕ) : ∃ k, K ≤ k ∧ ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → G.egirth = 5 → k ^ 2 + 1 + E ≤ Fintype.card V := by
  obtain ⟨j, hj⟩ : ∃ j, j = 12 * E ^ 2 + 10 * E + K + 8 := ⟨_, rfl⟩
  refine ⟨j ^ 2 + j + 1, by nlinarith, fun V _ G _ hr hg => ?_⟩
  have := nonempty_of_egirth hg
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (moore_bound hr hg.ge)
  rw [he]
  by_contra! c
  have eE : e ≤ E := by omega
  have b := excess_bound (s := 2 * j + 1) (by omega) ⟨j, rfl⟩ (by ring) hr hg.ge he
  have w : (e : ℝ) ^ (3 / 2 : ℝ) ≤ (E : ℝ) ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rpow_sq]
    have : e ^ 3 ≤ (E ^ 2) ^ 2 := by
      rcases Nat.eq_zero_or_pos e with z | z
      · rw [z]; positivity
      · calc e ^ 3 ≤ e ^ 4 := Nat.pow_le_pow_right z (by norm_num)
          _ ≤ E ^ 4 := Nat.pow_le_pow_left eE 4
          _ = _ := by ring
    exact_mod_cast this
  have eE' : (e : ℝ) ≤ E := by exact_mod_cast eE
  have hj' : (j : ℝ) = 12 * E ^ 2 + 10 * E + K + 8 := by exact_mod_cast hj
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  push_cast at b
  nlinarith [sq_nonneg (E : ℝ)]

/-- **The size of the excess.** For every `ε > 0` and every large `k` with `4 k - 3` a square, the excess is at least
`(1 - ε) (k / 36)^(1/3)`. -/
theorem excess_growth {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k s : ℕ, K ≤ k → 4 * k = s ^ 2 + 3 →
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree k → G.egirth = 5 →
      ∀ e : ℕ, Fintype.card V = k ^ 2 + 1 + e → (1 - ε) * ((k : ℝ) / 36) ^ (1 / 3 : ℝ) ≤ e := by
  obtain ⟨K, hK⟩ := exists_nat_gt (36 * (1 / ε ^ 2) ^ 3)
  refine ⟨K + 100, fun k s hk hs V _ G _ hr hg e he => ?_⟩
  have s17 : 17 ≤ s := by nlinarith
  have odd : Odd s := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨j, rfl⟩
    have : (j + j) ^ 2 = 4 * j ^ 2 := by ring
    omega
  have b := excess_bound s17 odd hs hr hg.ge he
  by_contra! c
  set z : ℝ := ((k : ℝ) / 36) ^ (1 / 3 : ℝ) with hz
  have z0 : 0 ≤ z := by positivity
  have z3 : z ^ 3 = k / 36 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have ε1 : ε < 1 := by
    by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) z0]
  have big : 1 / ε ^ 2 < z := by
    refine lt_of_pow_lt_pow_left₀ 3 z0 ?_
    have : (K : ℝ) ≤ k := by exact_mod_cast (by omega : K ≤ k)
    rw [z3]; linarith
  -- in terms of `r = √z`
  obtain ⟨r, hr0, hrz⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = z := ⟨√z, Real.sqrt_nonneg z, Real.sq_sqrt z0⟩
  have rε : 1 < ε * r := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, hrz, one_pow]
    rwa [div_lt_iff₀ (by positivity), mul_comm] at big
  have low : 12 * r ^ 3 ≤ s + 15 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (4 * k : ℝ) = s ^ 2 + 3 := by exact_mod_cast hs
    have r6 : (12 * r ^ 3) ^ 2 = 144 * z ^ 3 := by rw [← hrz]; ring
    rw [r6, z3]
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have up : (e : ℝ) ^ (3 / 2 : ℝ) ≤ (1 - ε) * r ^ 3 := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (by positivity))
    rw [rpow_sq]
    calc (e : ℝ) ^ 3 ≤ ((1 - ε) * z) ^ 3 := pow_le_pow_left₀ e0 c.le 3
      _ = (1 - ε) ^ 3 * r ^ 6 := by rw [← hrz]; ring
      _ ≤ (1 - ε) ^ 2 * r ^ 6 := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)) (by positivity)
      _ = _ := by ring
  have ez : (e : ℝ) ≤ r ^ 2 := by rw [hrz]; nlinarith
  have r2 : 0 < r ^ 2 := by
    have : 0 < r := by by_contra! h; nlinarith
    positivity
  nlinarith [mul_lt_mul_of_pos_right rε r2]

end GirthFive
