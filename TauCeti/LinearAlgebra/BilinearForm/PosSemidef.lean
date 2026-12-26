/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Positive-semidefinite bilinear forms

This file records a pointwise characterization of positive semidefiniteness for symmetric
bilinear forms. It converts `IsPosSemidef` into diagonal nonnegativity, the form consumed by
quadratic-form signature criteria and other pointwise positivity arguments. Over an ordered ring,
it also bounds the value of a form with nonnegative diagonal on a sum of `k` vectors by `k` times
the sum of their values, the inequality `‖x₁ + ⋯ + xₖ‖² ≤ k (‖x₁‖² + ⋯ + ‖xₖ‖²)` of inner
product spaces.

## Main results

* `LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg`: a symmetric bilinear form is
  positive-semidefinite exactly when its diagonal values are nonnegative.
* `LinearMap.BilinForm.IsNonneg.apply_sum_sum_le_card_mul_sum`: the value of a form with
  nonnegative diagonal on a sum of vectors is at most the number of summands times the sum of
  their values.
* `LinearMap.BilinForm.apply_sq_le_mul_of_apply_le_apply`: Cauchy-Schwarz against a majorant, for
  a symmetric form with nonnegative diagonal.
* `LinearMap.BilinForm.IsSymm.mem_orthogonal_of_apply_self_eq_zero`: on a subspace where a
  symmetric form is positive semidefinite, the vectors of zero square are orthogonal to the whole
  subspace.
* `LinearMap.BilinForm.IsSymm.sup_orthogonal_eq_top`: for a symmetric positive semidefinite form, a
  finite-dimensional subspace and its orthogonal span the space.
-/

public section

namespace LinearMap.BilinForm

/-- A symmetric bilinear form is positive-semidefinite if and only if its values on all vectors
are nonnegative. -/
@[grind =]
theorem isPosSemidef_iff_forall_nonneg {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [LE R] (B : LinearMap.BilinForm R M) (hB : B.IsSymm) :
    B.IsPosSemidef ↔ ∀ x, 0 ≤ B x x := by
  simp [isPosSemidef_def, isNonneg_def, hB]

section OrderedRing

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M]

/-- A bilinear form with nonnegative diagonal satisfies
`B (x₁ + ⋯ + xₖ) (x₁ + ⋯ + xₖ) ≤ k * (B x₁ x₁ + ⋯ + B xₖ xₖ)`. -/
theorem IsNonneg.apply_sum_sum_le_card_mul_sum {B : LinearMap.BilinForm R M}
    (hB : B.IsNonneg) (s : Finset ι) (x : ι → M) :
    B (∑ i ∈ s, x i) (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, B (x i) (x i) := by
  -- Each pair of cross terms satisfies `B(x, y) + B(y, x) ≤ B(x, x) + B(y, y)`, since
  -- `B(x - y, x - y) ≥ 0`.
  have hpair (i j : ι) : B (x i) (x j) + B (x j) (x i) ≤ B (x i) (x i) + B (x j) (x j) := by
    have h := hB.nonneg (x i - x j)
    simp only [map_sub, LinearMap.sub_apply] at h
    linarith
  have h := Finset.sum_le_sum fun j (_ : j ∈ s) ↦ Finset.sum_le_sum fun i (_ : i ∈ s) ↦ hpair i j
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hcomm : ∑ j ∈ s, ∑ i ∈ s, B (x j) (x i) = ∑ j ∈ s, ∑ i ∈ s, B (x i) (x j) :=
    Finset.sum_comm
  simp only [map_sum, LinearMap.sum_apply]
  linarith

/-- **Cauchy-Schwarz against a majorant.** If `F` is a symmetric positive semidefinite bilinear
form and `F x x ≤ F x z`, then `F x v ^ 2 ≤ F z z * F v v` for every `v`. -/
theorem apply_sq_le_mul_of_apply_le_apply (F : LinearMap.BilinForm R M)
    (hnonneg : ∀ x, 0 ≤ F x x) (hsymm : LinearMap.IsSymm F) {x z : M} (hle : F x x ≤ F x z)
    (v : M) : F x v ^ 2 ≤ F z z * F v v := by
  -- The hypothesis first bounds `F x x` by `F z z`, and then Cauchy-Schwarz bounds `F x v`.
  have hbound : F x x ≤ F z z := by
    nlinarith [F.apply_sq_le_of_symm hnonneg hsymm x z, hnonneg x, hnonneg z]
  exact (F.apply_sq_le_of_symm hnonneg hsymm x v).trans
    (mul_le_mul_of_nonneg_right hbound (hnonneg v))

/-- On a subspace `W` where a symmetric form is positive semidefinite, a vector of `W` with zero
square is orthogonal to all of `W`: it lies in the radical `W ⊓ B.orthogonal W` of the restriction.
This is `LinearMap.BilinForm.apply_apply_same_eq_zero_iff` for the restriction of `B` to `W`. -/
theorem IsSymm.mem_orthogonal_of_apply_self_eq_zero {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {W : Submodule R M} (hW : ∀ x ∈ W, 0 ≤ B x x) {w : M} (hw : w ∈ W)
    (hww : B w w = 0) : w ∈ B.orthogonal W := by
  refine mem_orthogonal_iff.mpr fun x hx ↦ ?_
  have h := ((B.restrict W).apply_apply_same_eq_zero_iff (fun y ↦ hW y y.property)
    (isSymm_iff.mp (hB.restrict W)) (x := ⟨w, hw⟩)).mp hww
  rw [hB.eq]
  simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨x, hx⟩

end OrderedRing

/-- For a symmetric positive semidefinite form, a finite-dimensional subspace `W` and its orthogonal
span the space. They need not be complementary: they meet in the vectors of `W` of zero square. -/
theorem IsSymm.sup_orthogonal_eq_top {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsSymm) (hnonneg : ∀ x, 0 ≤ B x x) (W : Submodule K V)
    [FiniteDimensional K W] : W ⊔ B.orthogonal W = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  -- On `W`, the functional `w ↦ B w x` vanishes on the radical, so some `p ∈ W` represents it.
  have hx : (B.flip x).domRestrict W ∈ (B.restrict W).ker.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).mpr fun w hw ↦ ?_
    have hww : B w w = 0 := by simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp hw) w
    have h := (B.apply_apply_same_eq_zero_iff hnonneg (isSymm_iff.mp hB)).mp hww
    simpa using LinearMap.congr_fun (LinearMap.mem_ker.mp h) x
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hx
  obtain ⟨p, hp⟩ := hx
  refine Submodule.mem_sup.mpr ⟨p, p.property, x - p, mem_orthogonal_iff.mpr fun w hw ↦ ?_,
    add_sub_cancel _ _⟩
  have h : B w p = B w x := by simpa using LinearMap.congr_fun hp ⟨w, hw⟩
  rw [map_sub, h, sub_self]

end LinearMap.BilinForm
