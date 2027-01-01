/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.QuadraticMinimizer
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Symmetric matrix quadratic forms

This file records the expansion of a symmetric matrix quadratic form along a line and the
first-order inequality at a minimizer on the standard simplex. It also expands the form when
a single coordinate is updated, as used to complete squares in Gaussian conditional densities.

For a symmetric matrix `M` over a field with `2 ≠ 0`, the quadratic function
`q v = v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` satisfies
`q v - q w = (v - w) ⬝ᵥ M *ᵥ (v - w) / 2` whenever `M *ᵥ w = b`.
For real positive semidefinite `M`, its minimizers are exactly the solutions of `M *ᵥ u = b`, and
it is bounded below exactly when such a solution exists.
For symmetric `G` over a field with `2 ≠ 0`, the generalized Tikhonov functional
`(y - A v) ⬝ᵥ G *ᵥ (y - A v) / 2 + v ⬝ᵥ D *ᵥ v / 2` has this shape with
`M = D + Aᵀ G A` and `b = Aᵀ G y`, up to a constant.

Changing one diagonal entry can also produce a singular matrix, as needed to attain a
positive corank in the definition of the Colin de Verdière invariant.

## Main results

* `Matrix.IsSymm.exists_add_diagonal_mulVec_eq_zero`: if one diagonal entry is negative and the
  complementary restriction is positive definite, changing any one diagonal entry can make the
  matrix singular.

* `Matrix.IsSymm.dotProduct_mulVec_div_two_sub_sub`: completing the square.
* `Matrix.PosSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff`: the minimizers of a positive
  semidefinite quadratic function are the solutions of `M *ᵥ u = b`.
* `Matrix.PosSemidef.forall_dotProduct_sub_dotProduct_mulVec_div_two_le_iff`: the upper bounds of
  `v ↦ b ⬝ᵥ v - v ⬝ᵥ M *ᵥ v / 2`, that is, of the conjugate of `v ↦ v ⬝ᵥ M *ᵥ v / 2` at `b`.
* `Matrix.convexOn_dotProduct_mulVec_self`: a quadratic form with nonnegative values is convex.
* `Matrix.IsSymm.dotProduct_sub_mulVec_div_two_add`: the generalized Tikhonov functional as a
  quadratic function.

* `Matrix.IsSymm.update_sub_dotProduct_mulVec`: expands the quadratic form after replacing
  a single coordinate of a centred vector.

* `Matrix.IsSymm.dotProduct_mulVec_add_smul`: over a commutative semiring, expands the quadratic
  form of a symmetric matrix along a line.
* `Matrix.IsSymm.mulVec_apply_le_of_isMinOn`: over a linearly ordered field, at a simplex
  minimizer, a coordinate of `M y` in the support of `y` is no larger than any other coordinate
  of `M y`.
-/

public section

namespace Matrix.IsSymm

open Finset

variable {n R : Type*} [Fintype n]

/-- The quadratic form of a symmetric matrix along the line through `y` in the direction `d`. -/
lemma dotProduct_mulVec_add_smul [CommSemiring R] {M : Matrix n n R} (hM : M.IsSymm)
    (y d : n → R) (t : R) :
    (y + t • d) ⬝ᵥ M *ᵥ (y + t • d) =
      y ⬝ᵥ M *ᵥ y + 2 * t * (d ⬝ᵥ M *ᵥ y) + t ^ 2 * (d ⬝ᵥ M *ᵥ d) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hM.dotProduct_mulVec_comm (x := y) (y := d)]
  ring

/-- At a minimizer `y` of the quadratic form of a symmetric matrix on the standard simplex, the
entry `(M y)ᵢ` at a coordinate in the support of `y` is the smallest entry of `M y`. -/
lemma mulVec_apply_le_of_isMinOn [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix n n R} (hM : M.IsSymm) {y : n → R} (hy : 0 ≤ y ∧ ∑ k, y k = 1)
    (hmin : IsMinOn (fun z ↦ z ⬝ᵥ M *ᵥ z) {z | 0 ≤ z ∧ ∑ k, z k = 1} y)
    {i : n} (hi : 0 < y i) (j : n) :
    (M *ᵥ y) i ≤ (M *ᵥ y) j := by
  classical
  -- Move mass `t` from the coordinate `i` to the coordinate `j`.
  set d : n → R := Pi.single j 1 - Pi.single i 1
  have hd : d ⬝ᵥ M *ᵥ y = (M *ᵥ y) j - (M *ᵥ y) i := by
    simp [d, sub_dotProduct]
  have hmem (t : R) (ht : 0 ≤ t) (hti : t ≤ y i) :
      0 ≤ y + t • d ∧ ∑ k, (y + t • d) k = 1 := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk : 0 ≤ y k := hy.1 k
      simp only [d, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs with hkj hki <;> subst_vars <;> linarith
    · simp [d, sum_add_distrib, ← mul_sum, hy.2]
  -- By minimality, the change `2 t a + t² c` of the form along the step is nonnegative.
  set a := (M *ᵥ y) j - (M *ᵥ y) i
  set c := d ⬝ᵥ M *ᵥ d
  have hkey (t : R) (ht : 0 < t) (hti : t ≤ y i) : 0 ≤ 2 * a + t * c := by
    have h := isMinOn_iff.mp hmin _ (hmem t ht.le hti)
    simp only [hM.dotProduct_mulVec_add_smul, hd] at h
    exact (mul_nonneg_iff_of_pos_left ht).mp (by linarith)
  -- If `a < 0`, a small enough step strictly lowers the form.
  by_contra! hlt
  have ha : 0 < -a := by linarith
  set t := min (y i) (-a / (|c| + 1))
  have ht : 0 < t := lt_min hi (div_pos ha (by positivity))
  have htc : t * (|c| + 1) ≤ -a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [hkey t ht (min_le_left _ _), le_abs_self c]

/-- The quadratic form `(x − μ)ᵀQ(x − μ)` along the fibre at site `i`: with `a` the centred
configuration with `a i = 0` and `t = y − μ_i`, it is `aᵀQa + 2 t ∑_{j ≠ i} Q_{ij}(x_j − μ_j)
+ Q_{ii} t²`. -/
theorem update_sub_dotProduct_mulVec [CommRing R] [DecidableEq n]
    {Q : Matrix n n R} (hQ : Q.IsSymm) (μ x : n → R) (i : n) (y : R) :
    (Function.update x i y - μ) ⬝ᵥ Q *ᵥ (Function.update x i y - μ) =
      Function.update (x - μ) i 0 ⬝ᵥ Q *ᵥ Function.update (x - μ) i 0 +
        2 * (y - μ i) * ∑ j ∈ univ.erase i, Q i j * (x j - μ j) + Q i i * (y - μ i) ^ 2 := by
  set a := Function.update (x - μ) i 0
  have hupd : Function.update x i y - μ = a + (y - μ i) • Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [a]
    · simp [a, hj]
  have hsa : (Q *ᵥ a) i = ∑ j ∈ univ.erase i, Q i j * (x j - μ j) := by
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i)]
    simp only [a, Function.update_self, mul_zero, zero_add]
    exact sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hj), Pi.sub_apply]
  rw [hupd, hQ.dotProduct_mulVec_add_smul]
  simp only [single_dotProduct, one_mul, hsa, mulVec_single, Pi.smul_apply, col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]
  ring

/-- Let the quadratic form of a symmetric matrix `N` be negative at the basis vector of `a` and
positive definite on the vectors which vanish at `a`. Then for every `b` the diagonal entry at `b`
can be changed so that the matrix becomes singular. -/
theorem exists_add_diagonal_mulVec_eq_zero [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {N : Matrix n n R} (hN : N.IsSymm)
    {a : n} (b : n) (hNa : N a a < 0)
    (hpos : ∀ x : n → R, x a = 0 → x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x) :
    ∃ t : R, ∃ f ≠ 0, (N + diagonal (Pi.single b t)) *ᵥ f = 0 := by
  -- a vector `f` for which all entries of `N f` except the one at `b` vanish
  obtain ⟨f, hf0, hf⟩ := exists_mulVec_eq_zero_iff.2
    (det_eq_zero_of_row_eq_zero (A := N.updateRow b 0) b (by simp))
  replace hf (x : n) (hx : x ≠ b) : (N *ᵥ f) x = 0 := by
    simpa [mulVec, updateRow_ne hx] using congrFun hf x
  suffices hfb : f b ≠ 0 by
    refine ⟨-(N *ᵥ f) b / f b, f, hf0, ?_⟩
    ext x
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
    rcases eq_or_ne x b with rfl | hx
    · simp [hfb]
    · simp [hf x hx, hx]
  intro hfb
  have hff : f ⬝ᵥ N *ᵥ f = 0 := sum_eq_zero fun x _ ↦ by
    rcases eq_or_ne x b with rfl | hx
    · rw [hfb, zero_mul]
    · rw [hf x hx, mul_zero]
  rcases eq_or_ne a b with rfl | hab
  · exact (hpos f hfb hf0).ne' hff
  -- the form at `f - f a • e_a`, which vanishes at `a`, is `(f a)² N a a`
  have hy : (f - Pi.single a (f a)) ⬝ᵥ N *ᵥ (f - Pi.single a (f a)) = f a ^ 2 * N a a := by
    have h1 : f ⬝ᵥ N *ᵥ Pi.single a (f a) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hN.eq, dotProduct_single, hf a hab, zero_mul]
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hff, h1]
    simp [single_dotProduct, hf a hab, mulVec_single]
    ring
  by_cases h0 : f - Pi.single a (f a) = 0
  · rw [h0, zero_dotProduct, eq_comm, mul_eq_zero, or_iff_left hNa.ne, sq_eq_zero_iff] at hy
    rw [hy, Pi.single_zero, sub_zero] at h0
    exact hf0 h0
  · have := hpos _ (by simp) h0
    rw [hy] at this
    exact this.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hNa.le)

end Matrix.IsSymm

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **Completing the square.** For a symmetric matrix `M` over a field with `2 ≠ 0`
and `M *ᵥ w = b`, the quadratic function `q v = v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` satisfies
`q v - q w = (v - w) ⬝ᵥ M *ᵥ (v - w) / 2`. -/
theorem IsSymm.dotProduct_mulVec_div_two_sub_sub {𝕜 : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    {M : Matrix ι ι 𝕜}
    (hM : M.IsSymm) {b w : ι → 𝕜} (hw : M *ᵥ w = b) (v : ι → 𝕜) :
    v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v - (w ⬝ᵥ M *ᵥ w / 2 - b ⬝ᵥ w) =
      (v - w) ⬝ᵥ M *ᵥ (v - w) / 2 := by
  rw [← hw, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hM.dotProduct_mulVec_comm (x := w) (y := v),
    dotProduct_comm (M *ᵥ w) v, dotProduct_comm (M *ᵥ w) w]
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- **The minimizers of a positive semidefinite quadratic function.** For a real positive
semidefinite matrix `M`, the function `v ↦ v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v` is minimal at `u` exactly
when `M *ᵥ u = b`. -/
theorem PosSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (b u : ι → ℝ) :
    (∀ v, u ⬝ᵥ M *ᵥ u / 2 - b ⬝ᵥ u ≤ v ⬝ᵥ M *ᵥ v / 2 - b ⬝ᵥ v) ↔ M *ᵥ u = b := by
  have hsymm : M.IsSymm := by simpa using hM.isHermitian
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · -- Along the residual `r = M u - b` the function is `t ↦ q u + t (r ⬝ r) + t² (r ⬝ M r) / 2`;
    -- this quadratic in `t` stays above `q u`, so its discriminant `(r ⬝ r)²` is at most `0`.
    set r := M *ᵥ u - b
    have hq (t : ℝ) : 0 ≤ r ⬝ᵥ M *ᵥ r / 2 * (t * t) + r ⬝ᵥ r * t + 0 := by
      have ht := h (u + t • r)
      rw [hsymm.dotProduct_mulVec_add_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at ht
      have hr : r ⬝ᵥ r = r ⬝ᵥ M *ᵥ u - b ⬝ᵥ r := by
        rw [dotProduct_sub, dotProduct_comm b]
      rw [hr]
      linarith
    have hd := discrim_le_zero hq
    rw [discrim, mul_zero, sub_zero] at hd
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1
      ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hd (sq_nonneg _))))
  · have h1 := hsymm.dotProduct_mulVec_div_two_sub_sub h v
    have hnn := hM.dotProduct_mulVec_nonneg (v - u)
    simp only [star_trivial] at hnn
    linarith

/-- **The conjugate of a positive semidefinite quadratic form.** For a positive semidefinite matrix
`M` over a linearly ordered field, the function `v ↦ b ⬝ᵥ v - v ⬝ᵥ M *ᵥ v / 2` is bounded above
by `r` exactly when `b` has a preimage `w` under `M` with `w ⬝ᵥ M *ᵥ w / 2 ≤ r`. In particular, the
function is unbounded above when `b` is not in the range of `M`. -/
theorem PosSemidef.forall_dotProduct_sub_dotProduct_mulVec_div_two_le_iff {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] {M : Matrix ι ι K}
    (hM : M.PosSemidef) {b : ι → K} {r : K} :
    (∀ v, b ⬝ᵥ v - v ⬝ᵥ M *ᵥ v / 2 ≤ r) ↔ ∃ w, M *ᵥ w = b ∧ w ⬝ᵥ M *ᵥ w / 2 ≤ r := by
  have hself {w : ι → K} (hw : M *ᵥ w = b) : b ⬝ᵥ w = w ⬝ᵥ M *ᵥ w := by
    rw [hw, dotProduct_comm]
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hr⟩ v ↦ ?_⟩
  · -- `b` is orthogonal to the kernel of `M`, along which the function is linear.
    obtain ⟨w, hw⟩ := (mem_range_mulVecLin_iff_forall_vecMul_eq_zero M b).2 fun k hk ↦ by
      have hquad : k ⬝ᵥ M *ᵥ k = 0 := by rw [dotProduct_mulVec, hk, zero_dotProduct]
      by_contra hne
      have hbound := h (((r + 1) / (k ⬝ᵥ b)) • k)
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hquad,
        mul_zero, zero_div, sub_zero, dotProduct_comm b k] at hbound
      have hcancel : (r + 1) / (k ⬝ᵥ b) * (k ⬝ᵥ b) = r + 1 := div_mul_cancel₀ _ hne
      linarith
    rw [mulVecLin_apply] at hw
    exact ⟨w, hw, by linarith [h w, hself hw]⟩
  · have hsq := hM.isHermitian.isSymm.dotProduct_mulVec_div_two_sub_sub hw v
    have hnonneg : 0 ≤ (v - w) ⬝ᵥ M *ᵥ (v - w) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v - w)
    linarith [hself hw]

/-- A quadratic form with nonnegative values is convex. The matrix need not be symmetric. -/
theorem convexOn_dotProduct_mulVec_self {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {M : Matrix ι ι R} (hM : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v) :
    ConvexOn R Set.univ fun v ↦ v ⬝ᵥ M *ᵥ v := by
  classical
  have hconv := QuadraticMap.convexOn_of_nonneg (Q := M.toQuadraticForm') fun v ↦ by
    simpa only [toQuadraticForm'_apply] using hM v
  exact hconv.congr fun v _ ↦ toQuadraticForm'_apply M v

/-- **The generalized Tikhonov functional as a quadratic function.** For a symmetric matrix `G`
over a field with `2 ≠ 0`, `(y - A v) ⬝ G (y - A v) / 2 + v ⬝ D v / 2` is the quadratic function
`v ⬝ (D + Aᵀ G A) v / 2 - (Aᵀ G y) ⬝ v` plus the constant `y ⬝ G y / 2`. -/
theorem IsSymm.dotProduct_sub_mulVec_div_two_add {κ 𝕜 : Type*} [Fintype κ] [Field 𝕜]
    [NeZero (2 : 𝕜)] {G : Matrix κ κ 𝕜} (hG : G.IsSymm) (A : Matrix κ ι 𝕜) (D : Matrix ι ι 𝕜)
    (y : κ → 𝕜) (v : ι → 𝕜) :
    (y - A *ᵥ v) ⬝ᵥ G *ᵥ (y - A *ᵥ v) / 2 + v ⬝ᵥ D *ᵥ v / 2 =
      v ⬝ᵥ (D + Aᵀ * G * A) *ᵥ v / 2 - ((Aᵀ * G) *ᵥ y) ⬝ᵥ v + y ⬝ᵥ G *ᵥ y / 2 := by
  have h1 : (A *ᵥ v) ⬝ᵥ G *ᵥ y = ((Aᵀ * G) *ᵥ y) ⬝ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_comm (Aᵀ *ᵥ _), dotProduct_mulVec v, vecMul_transpose]
  have h3 : v ⬝ᵥ (Aᵀ * G * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ G *ᵥ (A *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [add_mulVec, dotProduct_add, h3, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hG.dotProduct_mulVec_comm (x := y) (y := A *ᵥ v), h1]
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  ring

end Matrix
