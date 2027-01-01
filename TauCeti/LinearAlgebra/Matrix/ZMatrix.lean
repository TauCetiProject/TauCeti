/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Symmetric Z-matrices, nonnegative vectors and nonnegative inverses

A real square matrix is a *Z-matrix* when its off-diagonal entries are nonpositive. The generalized
Cartan matrix `2I - A` of a (multi)graph with adjacency matrix `A` is the basic example. This file
proves that a symmetric Z-matrix `M` whose quadratic form is not positive definite has a nonzero
vector `δ` with nonnegative entries and `M δ ≤ 0` entrywise.

For `M = 2I - A` the condition `M δ ≤ 0` reads `2 δᵢ ≤ ∑ⱼ Aᵢⱼ δⱼ` at every vertex. A positive
definite `M` admits no such `δ`, since `δᵀ M δ ≤ 0`, so for a symmetric Z-matrix the existence of
`δ` is equivalent to the failure of positive definiteness. Such a vector is the input to growth
arguments for algebras attached to a graph whose form `2I - A` is not positive definite.

More elementarily, over any linearly ordered ring the positive and negative parts of a
vector `x = x⁺ - x⁻` pair nonpositively under a Z-matrix `A`: `(x⁺)ᵀ A x⁻ ≤ 0`. When the ring is
commutative, replacing `x` by `|x|` does not increase the form, so for a positive
semidefinite Z-matrix `|x|` is a null vector whenever `x` is. This is how a nonnegative null
vector of a singular positive semidefinite generalized Cartan matrix is found.

For a positive definite Z-matrix, the same sign estimate forces the negative part of `x` to
vanish whenever `A x ≥ 0`. Applying this to the columns of the inverse shows that a positive
semidefinite Z-matrix with unit determinant has an entrywise nonnegative inverse.

## Main results

* `Matrix.PosDef.exists_mulVec_pos`: a positive definite matrix sends a nonzero nonnegative vector
  to a vector with a positive coordinate, so it admits no such `δ`.
* `Matrix.posPart_dotProduct_mulVec_negPart_nonpos`: with nonpositive off-diagonal entries, the
  positive and negative parts of a vector pair nonpositively.
* `Matrix.PosDef.nonneg_of_mulVec_nonneg`: for a positive definite Z-matrix, `A x ≥ 0` implies
  `x ≥ 0`.
* `Matrix.PosSemidef.inv_apply_nonneg_of_offDiag_nonpos`: the inverse of a positive semidefinite
  Z-matrix is entrywise nonnegative. Lean's inverse is zero when the determinant is a nonunit.
* `Matrix.abs_dotProduct_mulVec_abs_le`: the quadratic form of a Z-matrix does not increase when a
  vector is replaced by its entrywise absolute value.
* `Matrix.PosSemidef.mulVec_posPart_eq_zero`,
  `Matrix.PosSemidef.posPart_mul_entry_mul_negPart_eq_zero`:
  the positive part of a null vector is a null vector and each mixed summand vanishes.
* `Matrix.PosSemidef.mulVec_abs_eq_zero`: for a positive semidefinite Z-matrix, the entrywise
  absolute value of a null vector is a null vector.
* `Matrix.exists_nonneg_mulVec_nonpos_of_dotProduct_mulVec_nonpos`: a symmetric real Z-matrix
  with a nonzero vector `x` satisfying `xᵀ M x ≤ 0` has a nonzero nonnegative `δ` with `M δ ≤ 0`.
* `Matrix.exists_nonneg_mulVec_nonpos_of_not_posDef`: the same for a symmetric real Z-matrix that
  is not positive definite.

## References

* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Chapter 4, Theorem 4.3, where the
  finite, affine and indefinite types of a generalized Cartan matrix are separated by the signs of
  `M δ` for nonnegative vectors `δ`.
-/

public section

namespace Matrix

open Finset

variable {n : Type*} [Fintype n]

omit [Fintype n] in
/-- Each summand pairing the positive and negative parts through a Z-matrix is nonpositive. -/
theorem posPart_mul_entry_mul_negPart_nonpos {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] {A : Matrix n n R} (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (x : n → R) (i j : n) : x⁺ i * (A i j * x⁻ j) ≤ 0 := by
  have hp : 0 ≤ x⁺ i := posPart_nonneg x i
  have hn : 0 ≤ x⁻ j := negPart_nonneg x j
  rcases eq_or_ne i j with rfl | hij
  · rcases le_total 0 (x i) with h | h <;> simp [h]
  · exact mul_nonpos_of_nonneg_of_nonpos hp
      (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) hn)

/-- The positive and negative parts of a vector pair nonpositively when every off-diagonal entry
of the matrix is nonpositive: the diagonal terms vanish because the two parts have disjoint
supports. -/
theorem posPart_dotProduct_mulVec_negPart_nonpos {R : Type*} [Ring R]
    [LinearOrder R] [IsOrderedRing R] {A : Matrix n n R} (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (x : n → R) : x⁺ ⬝ᵥ A *ᵥ x⁻ ≤ 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ posPart_mul_entry_mul_negPart_nonpos hoff x i j

/-- A positive definite Z-matrix reflects entrywise nonnegativity of vectors. -/
theorem PosDef.nonneg_of_mulVec_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] [StarRing R] [TrivialStar R] {A : Matrix n n R} (hA : A.PosDef)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {x : n → R} (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  apply negPart_eq_zero.mp
  by_contra hn
  have hpos := hA.dotProduct_mulVec_pos hn
  rw [star_trivial] at hpos
  have hcross : x⁻ ⬝ᵥ A *ᵥ x⁺ ≤ 0 := by
    simpa only [posPart_neg, negPart_neg] using posPart_dotProduct_mulVec_negPart_nonpos hoff (-x)
  have h := dotProduct_nonneg_of_nonneg (negPart_nonneg x) hx
  have heq : A *ᵥ x⁺ - A *ᵥ x⁻ = A *ᵥ x := by rw [← mulVec_sub, posPart_sub_negPart]
  rw [← heq, dotProduct_sub] at h
  exact (not_lt_of_ge hcross) (lt_of_lt_of_le hpos (sub_nonneg.mp h))

/-- The inverse of a positive semidefinite Z-matrix is entrywise nonnegative.
When the determinant is a nonunit the nonsingular inverse is zero. -/
theorem PosSemidef.inv_apply_nonneg_of_offDiag_nonpos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [DecidableEq n]
    {A : Matrix n n R} (hA : A.PosSemidef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (i j : n) :
    0 ≤ A⁻¹ i j := by
  by_cases hu : IsUnit A.det
  · have hd := hA.posDef_of_det_ne_zero hu.ne_zero
    apply hd.nonneg_of_mulVec_nonneg hoff (x := A⁻¹.col j) _ i
    rw [← col_mul_eq_mulVec_col, mul_nonsing_inv _ hu]
    intro k
    by_cases h : k = j <;> simp [Matrix.col, h]
  · simp [nonsing_inv_apply_not_isUnit _ hu]

/-- **Taking entrywise absolute values does not increase the quadratic form of a Z-matrix.** The
diagonal terms are unchanged, while `x i * x j ≤ |x i| * |x j|` and the off-diagonal entries are
nonpositive. -/
theorem abs_dotProduct_mulVec_abs_le {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (x : n → R) :
    (fun i ↦ |x i|) ⬝ᵥ A *ᵥ (fun i ↦ |x i|) ≤ x ⬝ᵥ A *ᵥ x := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · have h := abs_mul_abs_self (x i)
    exact le_of_eq (by linear_combination A i i * h)
  · have h : x i * x j ≤ |x i| * |x j| := by
      rw [← abs_mul]
      exact le_abs_self _
    calc |x i| * (A i j * |x j|) = A i j * (|x i| * |x j|) := by ring
      _ ≤ A i j * (x i * x j) := mul_le_mul_of_nonpos_left h (hoff i j hij)
      _ = x i * (A i j * x j) := by ring

/-- **The entrywise absolute value of a null vector of a positive semidefinite Z-matrix is again a
null vector.** Its quadratic form lies between `0` and that of the original vector, and a vector on
which the form of a positive semidefinite matrix vanishes is a null vector. -/
theorem PosSemidef.mulVec_abs_eq_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [StarOrderedRing R] {A : Matrix n n R}
    (hA : A.PosSemidef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {x : n → R} (hx : A *ᵥ x = 0) :
    A *ᵥ (fun i ↦ |x i|) = 0 := by
  rw [← hA.dotProduct_mulVec_zero_iff, star_trivial]
  refine le_antisymm ?_ (by simpa using hA.dotProduct_mulVec_nonneg fun i ↦ |x i|)
  simpa [hx] using abs_dotProduct_mulVec_abs_le hoff x

/-- The positive part of a null vector of a positive semidefinite Z-matrix is a null vector. -/
theorem PosSemidef.mulVec_posPart_eq_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [StarOrderedRing R] {A : Matrix n n R}
    (hA : A.PosSemidef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {x : n → R} (hx : A *ᵥ x = 0) :
    A *ᵥ x⁺ = 0 := by
  have heq : A *ᵥ x⁺ = A *ᵥ x⁻ := by
    rw [← sub_eq_zero, ← mulVec_sub, posPart_sub_negPart, hx]
  rw [← hA.dotProduct_mulVec_zero_iff, star_trivial]
  refine le_antisymm ?_ (by simpa using hA.dotProduct_mulVec_nonneg x⁺)
  rw [heq]
  exact posPart_dotProduct_mulVec_negPart_nonpos hoff x

/-- Each summand pairing the positive and negative parts of a null vector of a positive
semidefinite Z-matrix vanishes. -/
theorem PosSemidef.posPart_mul_entry_mul_negPart_eq_zero
    {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [StarOrderedRing R] {A : Matrix n n R}
    (hA : A.PosSemidef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {x : n → R} (hx : A *ᵥ x = 0)
    (i j : n) : x⁺ i * (A i j * x⁻ j) = 0 := by
  have hn : A *ᵥ x⁻ = 0 := by
    have hx' : A *ᵥ (-x) = 0 := by rw [mulVec_neg, hx, neg_zero]
    simpa only [posPart_neg] using hA.mulVec_posPart_eq_zero hoff hx'
  have hs : ∑ k, x⁺ i * (A i k * x⁻ k) = 0 := by
    rw [← mul_sum, ← dotProduct, ← mulVec, hn, Pi.zero_apply, mul_zero]
  exact (sum_eq_zero_iff_of_nonpos fun k _ ↦
    posPart_mul_entry_mul_negPart_nonpos hoff x i k).mp hs j (mem_univ j)

/-- **A positive definite matrix is somewhere positive on each nonzero nonnegative vector.** If
`M` is positive definite over a linearly ordered ring with trivial star, then for every nonzero
vector `x` with nonnegative entries some coordinate of `M x` is positive. -/
theorem PosDef.exists_mulVec_pos {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]
    [PosMulMono R] [StarRing R] [TrivialStar R] {M : Matrix n n R} (hM : M.PosDef) {x : n → R}
    (hx0 : 0 ≤ x) (hx : x ≠ 0) : ∃ i, 0 < (M *ᵥ x) i := by
  by_contra! h
  have hpos := hM.dotProduct_mulVec_pos hx
  rw [star_trivial] at hpos
  exact hpos.not_ge (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hx0 i) (h i))

/-- **A symmetric Z-matrix with a nonpositive value of its form is nonpositive on a nonnegative
vector.**
Let `M` be a symmetric real matrix with nonpositive off-diagonal entries, and suppose that
`xᵀ M x ≤ 0` for some nonzero `x`. Then some nonzero vector `δ` with nonnegative entries satisfies
`M δ ≤ 0` entrywise. -/
theorem exists_nonneg_mulVec_nonpos_of_dotProduct_mulVec_nonpos {M : Matrix n n ℝ}
    (hM : M.IsSymm) (hM0 : ∀ i j, i ≠ j → M i j ≤ 0) {x : n → ℝ} (hx : x ≠ 0)
    (hxM : x ⬝ᵥ M *ᵥ x ≤ 0) :
    ∃ δ : n → ℝ, 0 ≤ δ ∧ δ ≠ 0 ∧ M *ᵥ δ ≤ 0 := by
  classical
  -- The entrywise absolute value of `x` has a form at most that of `x`.
  have habs : (fun i ↦ |x i|) ⬝ᵥ M *ᵥ (fun i ↦ |x i|) ≤ 0 :=
    (abs_dotProduct_mulVec_abs_le hM0 x).trans hxM
  -- Normalizing it gives a point of the standard simplex with nonpositive form.
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  set s := ∑ i, |x i|
  have hs : 0 < s :=
    lt_of_lt_of_le (abs_pos.mpr hi₀) (single_le_sum (fun i _ ↦ abs_nonneg (x i)) (mem_univ i₀))
  set y₀ : n → ℝ := s⁻¹ • fun i ↦ |x i|
  set K : Set (n → ℝ) := {z | 0 ≤ z ∧ ∑ k, z k = 1}
  have hy₀ : y₀ ∈ K := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [y₀, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    simp only [y₀, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have hqy₀ : y₀ ⬝ᵥ M *ᵥ y₀ ≤ 0 := by
    simp only [y₀, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) habs)
  -- The form attains its minimum on the compact standard simplex.
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset ?_ fun z hz ↦
      ⟨hz.1, fun k ↦ (single_le_sum (fun l _ ↦ hz.1 l) (mem_univ k)).trans_eq hz.2⟩
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hcont : Continuous fun z : n → ℝ ↦ z ⬝ᵥ M *ᵥ z :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨y₀, hy₀⟩ hcont.continuousOn
  refine ⟨y, hy.1, fun h ↦ by simpa [h] using hy.2, fun i ↦ ?_⟩
  have hyi : 0 ≤ y i := hy.1 i
  rcases hyi.lt_or_eq with hi | hi
  · calc (M *ᵥ y) i = ∑ j, y j * (M *ᵥ y) i := by rw [← sum_mul, hy.2, one_mul]
      _ ≤ ∑ j, y j * (M *ᵥ y) j := sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hM.mulVec_apply_le_of_isMinOn hy hmin hi j) (hy.1 j)
      _ = y ⬝ᵥ M *ᵥ y := rfl
      _ ≤ y₀ ⬝ᵥ M *ᵥ y₀ := isMinOn_iff.mp hmin _ hy₀
      _ ≤ 0 := hqy₀
  · simp only [mulVec, dotProduct, Pi.zero_apply]
    refine sum_nonpos fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [← hi, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hM0 i j hij) (hy.1 j)

/-- **A symmetric Z-matrix that is not positive definite is nonpositive on a nonnegative
vector.**
If a symmetric real matrix `M` with nonpositive off-diagonal entries is not positive definite, then
some nonzero vector `δ` with nonnegative entries satisfies `M δ ≤ 0` entrywise. -/
theorem exists_nonneg_mulVec_nonpos_of_not_posDef {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hM0 : ∀ i j, i ≠ j → M i j ≤ 0) (h : ¬ M.PosDef) :
    ∃ δ : n → ℝ, 0 ≤ δ ∧ δ ≠ 0 ∧ M *ᵥ δ ≤ 0 := by
  rw [posDef_iff_dotProduct_mulVec] at h
  push Not at h
  obtain ⟨x, hx, hxM⟩ := h (isHermitian_iff_isSymm.mpr hM)
  exact exists_nonneg_mulVec_nonpos_of_dotProduct_mulVec_nonpos hM hM0 hx (by simpa using hxM)

end Matrix
