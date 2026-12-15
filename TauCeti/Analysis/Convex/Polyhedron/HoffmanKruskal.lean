/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Logic.Function.Extend

/-!
# The Hoffman–Kruskal theorem

An integer matrix is totally unimodular exactly when, for every integer right-hand side,
all vertices of its nonnegative inequality polyhedron have integer coordinates.
The nonnegativity constraints are essential: an inequality polyhedron can have no vertices
even when its constraint matrix has a minor of determinant different from `0`, `1`, and `-1`.

The converse uses each nonsingular square minor to construct vertices supported on its
columns. Translating a solution by an integer vector makes it nonnegative; rounding the
unused constraints upwards gives an integer right-hand side. Integrality of these vertices
then makes multiplication by the minor surjective over the integers, so its determinant
is a unit.

The vertex criterion and forward integrality theorem hold over any linearly ordered field.

## Main results

* `Matrix.isTotallyUnimodular_iff_forall_extremePoints`: the Hoffman–Kruskal equivalence.
* `Matrix.IsTotallyUnimodular.integral_of_mem_extremePoints_nonneg`: its forward direction.
* `Matrix.mem_extremePoints_nonneg_iff_forall_tight`: the nonnegative vertex criterion.
* `Matrix.mem_extremePoints_nonneg_of_isUnit_det_submatrix`: vertices supported on a
  nonsingular minor whose rows are tight.
* `Matrix.isUnit_det_of_forall_nonneg_mulVec_eq_intCast`: integral nonnegative solutions force a
  unit determinant.
* `Matrix.det_ne_zero_of_forall_nonneg_mulVec_eq_intCast`: they force a nonzero determinant.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017,
  Corollary 8.2a, pp. 137–138.
* A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*,
  in *Linear Inequalities and Related Systems*, Princeton University Press, 1956, 223–246.
-/

public section

open Set Function

namespace Matrix

variable {m n : Type*} [Finite m] [Fintype n]

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A feasible nonnegative vector is a vertex precisely when the tight matrix rows, together
with its zero coordinates, annihilate no nonzero direction. -/
theorem mem_extremePoints_nonneg_iff_forall_tight {A : Matrix m n 𝕜} {b : m → 𝕜}
    {x : n → 𝕜} (hx : 0 ≤ x ∧ A *ᵥ x ≤ b) :
    x ∈ extremePoints 𝕜 {y | 0 ≤ y ∧ A *ᵥ y ≤ b} ↔
      ∀ c : n → 𝕜, (∀ i, (A *ᵥ x) i = b i → (A *ᵥ c) i = 0) →
        (∀ j, x j = 0 → c j = 0) → c = 0 := by
  classical
  let D : Matrix (m ⊕ n) n 𝕜 := fromRows A (-1)
  have hP : {y | D *ᵥ y ≤ Sum.elim b 0} = {y | 0 ≤ y ∧ A *ᵥ y ≤ b} := by
    ext y
    simp [D, Pi.le_def, Sum.forall, neg_mulVec, and_comm]
  have hxD : D *ᵥ x ≤ Sum.elim b 0 := (Set.ext_iff.mp hP x).mpr hx
  rw [← hP, mem_extremePoints_iff_forall_tight hxD]
  simp [D, Sum.forall, neg_mulVec]

/-- Vertices remain integral after adding nonnegativity constraints to a totally unimodular
integer system. -/
theorem IsTotallyUnimodular.integral_of_mem_extremePoints_nonneg {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {x : n → 𝕜}
    (hx : x ∈ extremePoints 𝕜
      {y | 0 ≤ y ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ y ≤ fun i => (b i : 𝕜)}) :
    ∀ j, ∃ k : ℤ, x j = k := by
  classical
  let D : Matrix (m ⊕ n) n ℤ := fromRows A (-1)
  have hD : D.IsTotallyUnimodular := hA.fromRows_unitlike fun _ j =>
    ⟨j, .neg, funext fun k => by by_cases h : j = k <;> simp [h]⟩
  have hP : {y | D.map ((↑) : ℤ → 𝕜) *ᵥ y ≤
      fun i => ((Sum.elim b 0 i : ℤ) : 𝕜)} =
      {y | 0 ≤ y ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ y ≤ fun i => (b i : 𝕜)} := by
    ext y
    simp [D, fromRows_map, Matrix.map_neg, Pi.le_def, Sum.forall, neg_mulVec, and_comm]
  exact hD.integral_of_mem_extremePoints (hP ▸ hx)

/-- A feasible nonnegative vector supported on the columns of a nonsingular square minor is
a vertex if the corresponding rows are tight. -/
theorem mem_extremePoints_nonneg_of_isUnit_det_submatrix {k : Type*} [Fintype k]
    [DecidableEq k] {A : Matrix m n 𝕜} {b : m → 𝕜} {x : n → 𝕜}
    {f : k → m} {g : k → n}
    (hB : IsUnit (A.submatrix f g).det) (hx : 0 ≤ x ∧ A *ᵥ x ≤ b)
    (htight : ∀ i, (A *ᵥ x) (f i) = b (f i))
    (hsupp : ∀ j, j ∉ range g → x j = 0) :
    x ∈ extremePoints 𝕜 {y | 0 ≤ y ∧ A *ᵥ y ≤ b} := by
  classical
  have hg : Injective g := fun i j hij =>
    (linearIndependent_cols_of_det_ne_zero hB.ne_zero).injective (by ext r; simp [hij])
  refine (mem_extremePoints_nonneg_iff_forall_tight hx).mpr fun c hc hz => ?_
  have hext : g.extend (c ∘ g) 0 = c :=
    extend_comp_eq_of_forall_notMem_range fun j hj => hz j (hsupp j hj)
  have hker : A.submatrix f g *ᵥ (c ∘ g) = 0 := by
    have hmul := mulVec_extend_zero hg A (c ∘ g)
    rw [hext] at hmul
    ext i
    exact (congrFun hmul (f i)).symm.trans (hc _ (htight i))
  have hzero : c ∘ g = 0 :=
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hB))
      (hker.trans (mulVec_zero _).symm)
  rw [← hext, hzero]
  exact extend_const g 0

end OrderedField

/-- A square integer matrix `B` has a nonzero determinant if each nonnegative real solution `z`
of `B z = d` with `d` integral is integral. -/
theorem det_ne_zero_of_forall_nonneg_mulVec_eq_intCast {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℤ}
    (h : ∀ z : k → ℝ, 0 ≤ z → ∀ d : k → ℤ, B.map ((↑) : ℤ → ℝ) *ᵥ z = (fun i => (d i : ℝ)) →
      ∀ j, ∃ v : ℤ, z j = v) :
    B.det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hBc⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have hj' : (c j : ℝ) ≠ 0 := by exact_mod_cast hj
  -- Shift the kernel vector `c / (2 c j)` into the orthant by an integer vector `N`.
  let N : k → ℤ := fun _ => ∑ i, |c i|
  let z : k → ℝ := (fun i => (N i : ℝ)) + (2 * (c j : ℝ))⁻¹ • fun i => (c i : ℝ)
  have hz : 0 ≤ z := fun i => by
    have h1 : (1 : ℝ) ≤ |2 * (c j : ℝ)| := by
      rw [abs_mul, abs_two]
      have : (1 : ℝ) ≤ |(c j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      linarith
    have h2 : |(c i : ℝ)| ≤ (N i : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast Finset.single_le_sum (f := fun l => |c l|)
        (fun l _ => abs_nonneg (c l)) (Finset.mem_univ i)
    have h3 : |(c i : ℝ) / (2 * c j)| ≤ |(c i : ℝ)| := by
      rw [abs_div]
      exact div_le_self (abs_nonneg _) h1
    have h4 := neg_abs_le ((c i : ℝ) / (2 * c j))
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, inv_mul_eq_div]
    linarith
  obtain ⟨v, hv⟩ := h z hz (B *ᵥ N) (by
    rw [mulVec_add, mulVec_smul, map_intCast_mulVec, map_intCast_mulVec, hBc]
    ext i
    simp) j
  have hzj : z j = (N j : ℝ) + 1 / 2 := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hj', mul_one, one_div]
  have h2 : (2 : ℝ) * ((v - N j : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have h2' : 2 * (v - N j) = 1 := by exact_mod_cast h2
  omega

/-- A square integer matrix `B` has a unit determinant if each nonnegative real solution `z` of
`B z = d` with `d` integral is integral. -/
theorem isUnit_det_of_forall_nonneg_mulVec_eq_intCast {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℤ}
    (h : ∀ z : k → ℝ, 0 ≤ z → ∀ d : k → ℤ, B.map ((↑) : ℤ → ℝ) *ᵥ z = (fun i => (d i : ℝ)) →
      ∀ j, ∃ v : ℤ, z j = v) :
    IsUnit B.det := by
  have hdet := det_ne_zero_of_forall_nonneg_mulVec_eq_intCast h
  have hB : IsUnit (B.map ((↑) : ℤ → ℝ)).det := isUnit_det_map_intCast hdet
  refine (isUnit_iff_isUnit_det B).mp (mulVec_surjective_iff_isUnit.mp fun v => ?_)
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hB) (fun i => (v i : ℝ))
  -- Translate a real solution into the nonnegative orthant by an integer vector.
  let u : k → ℤ := fun j => ⌈-w j⌉
  let z : k → ℝ := (fun j => (u j : ℝ)) + w
  have hz : 0 ≤ z := fun j => by
    dsimp [z, u]
    linarith [Int.le_ceil (-w j)]
  have hdz : B.map ((↑) : ℤ → ℝ) *ᵥ z = fun i => ((B *ᵥ u + v) i : ℝ) := by
    dsimp only [z]
    rw [mulVec_add, map_intCast_mulVec, hw]
    ext i
    simp
  choose q hq using h z hz _ hdz
  have hqeq : B *ᵥ q = B *ᵥ u + v := by
    have hreal : B.map ((↑) : ℤ → ℝ) *ᵥ (fun j => (q j : ℝ)) =
        fun i => ((B *ᵥ u + v) i : ℝ) := by
      rw [← funext hq]
      exact hdz
    rw [map_intCast_mulVec] at hreal
    ext i
    exact_mod_cast congrFun hreal i
  refine ⟨q - u, ?_⟩
  rw [mulVec_sub, hqeq]
  abel

private theorem integral_of_nonneg_solution_submatrix {A : Matrix m n ℤ}
    (hA : ∀ b : m → ℤ, ∀ x ∈ extremePoints ℝ
      {y | 0 ≤ y ∧ A.map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun i => (b i : ℝ)},
        ∀ j, ∃ z : ℤ, x j = z)
    {k : ℕ} {f : Fin k → m} {g : Fin k → n} (hf : Injective f) (hg : Injective g)
    (hB : IsUnit ((A.map ((↑) : ℤ → ℝ)).submatrix f g).det)
    {z : Fin k → ℝ} (hz : 0 ≤ z) {d : Fin k → ℤ}
    (hd : (A.map ((↑) : ℤ → ℝ)).submatrix f g *ᵥ z = fun i => (d i : ℝ)) :
    ∀ j, ∃ v : ℤ, z j = v := by
  classical
  let x : n → ℝ := g.extend z 0
  let b : m → ℤ := f.extend d (fun i => ⌈(A.map ((↑) : ℤ → ℝ) *ᵥ x) i⌉)
  have htight (i : Fin k) : (A.map ((↑) : ℤ → ℝ) *ᵥ x) (f i) = d i := by
    rw [mulVec_extend_zero hg]
    exact congrFun hd i
  have hfeas : 0 ≤ x ∧ A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ) := by
    constructor
    · intro j
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        simpa [x, hg.extend_apply] using hz i
      · simp [x, extend_apply', hj]
    · intro i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := hi
        simp [b, hf.extend_apply, htight]
      · simpa [b, extend_apply', hi] using Int.le_ceil ((A.map ((↑) : ℤ → ℝ) *ᵥ x) i)
  have hvertex := mem_extremePoints_nonneg_of_isUnit_det_submatrix hB hfeas
    (fun i => by simpa [b, hf.extend_apply] using htight i)
    (fun j hj => extend_apply' (f := g) z (0 : n → ℝ) j hj)
  intro j
  simpa [x, hg.extend_apply] using hA b x hvertex (g j)

private theorem isUnit_det_submatrix_of_integral_extremePoints {A : Matrix m n ℤ}
    (hA : ∀ b : m → ℤ, ∀ x ∈ extremePoints ℝ
      {y | 0 ≤ y ∧ A.map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun i => (b i : ℝ)},
        ∀ j, ∃ z : ℤ, x j = z)
    {k : ℕ} {f : Fin k → m} {g : Fin k → n} (hf : Injective f) (hg : Injective g)
    (hdet : (A.submatrix f g).det ≠ 0) : IsUnit (A.submatrix f g).det :=
  isUnit_det_of_forall_nonneg_mulVec_eq_intCast fun _ hz _ hd =>
    integral_of_nonneg_solution_submatrix hA hf hg (isUnit_det_map_intCast hdet) hz hd

/-- **The Hoffman–Kruskal theorem.** An integer matrix is totally unimodular if and only if
every vertex of every nonnegative inequality polyhedron with that matrix and an integer
right-hand side has integer coordinates. -/
theorem isTotallyUnimodular_iff_forall_extremePoints (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ b : m → ℤ, ∀ x ∈ extremePoints ℝ
        {y | 0 ≤ y ∧ A.map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun i => (b i : ℝ)},
          ∀ j, ∃ z : ℤ, x j = z := by
  constructor
  · intro hA b x hx
    exact hA.integral_of_mem_extremePoints_nonneg hx
  · intro hA k f g hf hg
    by_cases hdet : (A.submatrix f g).det = 0
    · exact ⟨0, by simp [hdet]⟩
    · rcases Int.isUnit_iff.mp
        (isUnit_det_submatrix_of_integral_extremePoints hA hf hg hdet) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩

end Matrix
