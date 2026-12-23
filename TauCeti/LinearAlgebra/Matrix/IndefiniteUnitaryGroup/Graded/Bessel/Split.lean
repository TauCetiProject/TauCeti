/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group

/-!
# The graded Bessel group of the split form

For a string of odd length `2ϱ + 1`, the graded Gram matrix `gradedGram X (2ϱ + 1) N` is the split
form `splitGram ϱ (middleGram N)` read in the basis `gradedSplitEquiv X ϱ`
(`TauCeti.splitGramGrading`). In these coordinates the grade of a basis vector is `2ϱ - 2ℓ`, for
`ℓ` its level (`TauCeti.gradedGrade_gradedSplitEquiv_symm`), the string vectors of grade `≥ 0` are
the frame `e₀, …, e_{ϱ-1}, z`, and the graded Bessel group is the Bessel subgroup `S` of the split
form (`TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff`,
`TauCeti.map_besselS_splitGramGrading_unitaryGroupEquiv`).

## Main results

* `TauCeti.gradedGrade_gradedSplitEquiv_symm`: the grade is `2ϱ - 2 · splitLevel`.
* `TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff`: an isometry of the split
  form lies in `besselS` if and only if its graded coordinates lie in the graded Bessel group.
* `TauCeti.map_besselS_splitGramGrading_unitaryGroupEquiv`: the graded coordinates carry `besselS`
  onto `gradedBesselGroup X (2ϱ + 1) N`.
* `TauCeti.frameEquiv_diagonal_mem_besselS_iff`: a diagonal change of frame between two split forms
  carries one Bessel subgroup onto the other.

## Attribution

This compares two forms of the Bessel group `R = U ⋊ H` that
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean) uses side by
side: the global Bessel group of a grading (`New.Grading.besselGroup` in
`src/Lib/Weil/Periods/Grading.lean`) and the local group `𝔰.besselGraph` at a real place, which
`New.Filling.Fits.besselRealToPi` in `src/New/Spanning/Unfolding/BesselFormula.lean` matches place
by place.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {ϱ : ℕ}
  {N : R}

omit [Fintype X] [DecidableEq X] in
/-- In the coordinates `gradedSplitEquiv X ϱ`, the grade of a basis vector of level `ℓ` is
`2ϱ - 2ℓ`. -/
theorem gradedGrade_gradedSplitEquiv_symm (i : SplitIndex ϱ (X ⊕ Unit)) :
    gradedGrade X (2 * ϱ + 1) ((gradedSplitEquiv X ϱ).symm i) = 2 * ϱ - 2 * (splitLevel i : ℤ) := by
  rcases i with a | (x | u) | a
  · simp
  · simp
  · simp
  · have := a.isLt
    simp only [gradedSplitEquiv_symm_inr_inr, gradedGrade_inr, splitLevel_eStar]
    push_cast [Nat.cast_sub (by omega : (a : ℕ) ≤ 2 * ϱ)]
    ring

omit [Fintype X] [DecidableEq X] in
/-- The string vectors of the graded basis go to basis vectors of the split form of floor at most
`ϱ`: the vectors `e_a`, `e*_a` and `z`. -/
theorem besselFloor_gradedSplitEquiv_inr_le (b : Fin (2 * ϱ + 1)) :
    besselFloor (gradedSplitEquiv X ϱ (.inr b)) ≤ ϱ := by
  rw [gradedSplitEquiv_inr]
  split_ifs with h h'
  · simp only [besselFloor_inl]; omega
  · simp
  · simp only [besselFloor_eStar]; omega

/-- **The graded Bessel group of the split form is `besselS`.** An isometry `g` of
`splitGram ϱ (middleGram N)` lies in the Bessel subgroup `besselS` if and only if its matrix in the
graded coordinates of `splitGramGrading X ϱ N` lies in the graded Bessel group. -/
theorem splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))} :
    (splitGramGrading X ϱ N).unitaryGroupEquiv g ∈ gradedBesselGroup X (2 * ϱ + 1) N ↔
      g ∈ besselS ϱ (middleGram (κ := X) N) := by
  simp only [mem_gradedBesselGroup_iff, Matrix.Grading.coe_unitaryGroupEquiv,
    splitGramGrading_indexEquiv, Equiv.symm_symm, submatrix_apply, mem_partialUnitriangularSubgroup]
  constructor
  · intro h i j hij hj
    have hlt : splitLevel j < ϱ + 1 := by omega
    obtain ⟨b, hb⟩ : ∃ b, (gradedSplitEquiv X ϱ).symm j = .inr b := by
      rcases j with a | (x | u) | a
      · exact ⟨_, gradedSplitEquiv_symm_inl ϱ a⟩
      · simp at hj
      · exact ⟨_, gradedSplitEquiv_symm_inr_inl_inr ϱ u⟩
      · exact ⟨_, gradedSplitEquiv_symm_inr_inr ϱ a⟩
    have h_eq := h ((gradedSplitEquiv X ϱ).symm i) b
      (by rw [← hb, gradedGrade_gradedSplitEquiv_symm]; omega)
      (by rw [← hb, gradedGrade_gradedSplitEquiv_symm, gradedGrade_gradedSplitEquiv_symm]; omega)
    rw [← hb, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h_eq
    simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using h_eq
  · intro h i b hb0 hib
    obtain ⟨i, rfl⟩ := (gradedSplitEquiv X ϱ).symm.surjective i
    have hb := (gradedSplitEquiv X ϱ).symm_apply_apply (.inr b)
    rw [← hb, gradedGrade_gradedSplitEquiv_symm] at hb0
    rw [← hb, gradedGrade_gradedSplitEquiv_symm, gradedGrade_gradedSplitEquiv_symm] at hib
    have h_eq := h i (gradedSplitEquiv X ϱ (.inr b)) (by omega)
      (.inl ⟨by have := besselFloor_gradedSplitEquiv_inr_le (X := X) b; omega, by omega⟩)
    rw [Equiv.apply_symm_apply]
    simpa only [Matrix.one_apply, Equiv.symm_apply_eq] using h_eq

/-- The graded coordinates of `splitGramGrading X ϱ N` carry the Bessel subgroup `besselS` of the
split form onto the graded Bessel group. -/
theorem map_besselS_splitGramGrading_unitaryGroupEquiv :
    (besselS ϱ (middleGram (κ := X) N)).map
        (splitGramGrading X ϱ N).unitaryGroupEquiv.toMonoidHom =
      gradedBesselGroup X (2 * ϱ + 1) N := by
  ext g
  rw [Subgroup.mem_map_equiv, ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff,
    MulEquiv.apply_symm_apply]

/-- A change of frame by an invertible diagonal matrix carries the Bessel subgroup of one split
form onto that of the other: if `d = diag t` pulls `splitGram ϱ T` back to `splitGram ϱ T'`, then
`d⁻¹ g d` lies in `besselS ϱ T'` exactly when `g` lies in `besselS ϱ T`. -/
theorem frameEquiv_diagonal_mem_besselS_iff {T T' : Matrix (X ⊕ Unit) (X ⊕ Unit) R}
    {t : BesselIndex ϱ X → Rˣ}
    (h : star ((GeneralLinearGroup.diagonal t : GL (BesselIndex ϱ X) R) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) R) * splitGram ϱ T *
      (GeneralLinearGroup.diagonal t : GL (BesselIndex ϱ X) R) = splitGram ϱ T')
    {g : unitaryGroupOf (splitGram ϱ T)} :
    unitaryGroupOf.frameEquiv h g ∈ besselS ϱ T' ↔ g ∈ besselS ϱ T := by
  simp only [mem_partialUnitriangularSubgroup]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have h_entry : ((unitaryGroupOf.frameEquiv h g : GL (BesselIndex ϱ X) R) :
      Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) R) i j =
        ((t i)⁻¹ : Rˣ) * ((g : GL (BesselIndex ϱ X) R) : Matrix _ _ R) i j * t j := by
    simp [unitaryGroupOf.coe_frameEquiv, GeneralLinearGroup.diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
  rw [h_entry]
  rcases eq_or_ne i j with rfl | hij
  · simp only [one_apply_eq, mul_comm _ (t i : R), ← mul_assoc, Units.mul_inv, one_mul]
  · simp only [one_apply_ne hij, Units.mul_right_eq_zero, Units.mul_left_eq_zero]

end TauCeti
