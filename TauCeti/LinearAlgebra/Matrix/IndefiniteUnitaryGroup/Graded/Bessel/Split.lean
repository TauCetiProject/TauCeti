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
`ℓ` its level (`TauCeti.two_mul_splitLevel_gradedSplitEquiv`), the string vectors of grade `≥ 0` are
the frame `e₀, …, e_{ϱ-1}, z` (`TauCeti.gradedSplitEquiv_inr_eq_besselFrame`), and the graded
Bessel group is the Bessel subgroup `S` of the split form.

## Main results

* `TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff`: an isometry of the split
  form lies in `besselS` if and only if its graded coordinates lie in the graded Bessel group.
* `TauCeti.map_besselS_splitGramGrading_unitaryGroupEquiv`: the graded coordinates carry `besselS`
  onto `gradedBesselGroup X (2ϱ + 1) N`.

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

/-- **The graded Bessel group of the split form is `besselS`.** An isometry `g` of
`splitGram ϱ (middleGram N)` lies in the Bessel subgroup `besselS` if and only if its matrix in the
graded coordinates of `splitGramGrading X ϱ N` lies in the graded Bessel group. -/
theorem splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))} :
    (splitGramGrading X ϱ N).unitaryGroupEquiv g ∈ gradedBesselGroup X (2 * ϱ + 1) N ↔
      g ∈ besselS ϱ (middleGram (κ := X) N) := by
  simp only [mem_gradedBesselGroup_iff, Matrix.Grading.coe_unitaryGroupEquiv,
    splitGramGrading_indexEquiv, Equiv.symm_symm, submatrix_apply, gradedGrade_inr]
  constructor
  · refine fun h ↦ mem_partialUnitriangularSubgroup.2 fun i j hij hj ↦ ?_
    obtain ⟨hjf, hjl⟩ := hj.resolve_right (lt_irrefl _)
    obtain ⟨b, -, rfl⟩ := exists_besselFrame_eq_of_besselFloor_lt hjf hjl le_rfl
    obtain ⟨i, rfl⟩ := (gradedSplitEquiv X ϱ).surjective i
    have hb : (b : ℕ) ≤ ϱ := Nat.lt_succ_iff.1 b.isLt
    have ha := gradedSplitEquiv_inr_eq_besselFrame (X := X) (a := ⟨b, by omega⟩) hb
    have hi := two_mul_splitLevel_gradedSplitEquiv ϱ i
    rw [splitLevel_besselFrame] at hij
    rw [← ha]
    simpa only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] using
      h i ⟨b, by omega⟩ (by push_cast; omega) (by push_cast; omega)
  · intro hg i b hb0 hib
    have hb : b.val ≤ ϱ := by omega
    obtain ⟨i, rfl⟩ := (gradedSplitEquiv X ϱ).symm.surjective i
    have hi := two_mul_splitLevel_gradedSplitEquiv ϱ ((gradedSplitEquiv X ϱ).symm i)
    rw [Equiv.apply_symm_apply] at hi ⊢
    have h_eq := apply_besselFrame_of_mem_partialUnitriangularSubgroup hg
      (b := ⟨b, by omega⟩) (by simp; omega) (k := i) (by push_cast at hib ⊢; omega)
    rw [← gradedSplitEquiv_inr_eq_besselFrame hb] at h_eq
    rw [h_eq]
    simp only [Matrix.one_apply, Equiv.symm_apply_eq]

/-- The graded coordinates of `splitGramGrading X ϱ N` carry the Bessel subgroup `besselS` of the
split form onto the graded Bessel group. -/
theorem map_besselS_splitGramGrading_unitaryGroupEquiv :
    (besselS ϱ (middleGram (κ := X) N)).map
        (splitGramGrading X ϱ N).unitaryGroupEquiv.toMonoidHom =
      gradedBesselGroup X (2 * ϱ + 1) N := by
  ext g
  rw [Subgroup.mem_map_equiv, ← splitGramGrading_unitaryGroupEquiv_mem_gradedBesselGroup_iff,
    MulEquiv.apply_symm_apply]

end TauCeti
