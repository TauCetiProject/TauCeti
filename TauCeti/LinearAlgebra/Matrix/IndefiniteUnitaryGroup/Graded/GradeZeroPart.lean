/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.GradeZero
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Determinant

/-!
# The part of grade zero of the inverse transpose of a graded Gram matrix

Let `Y` be a grading of `J` by `(X, m, N, c)` with a string of even length `m`. No string vector
has grade zero, so the basis vectors in `X` form the part of grade zero
(`TauCeti.GradeZeroPart`) of `J⁻¹ᵀ` for the negated grades, with Gram matrix `1`
(`Matrix.Grading.invTransposeGradeZeroPart`).

The matrix `J⁻¹ᵀ` is the second factor of the Gram matrix `A ⊗ₖ J⁻¹ᵀ` on the matrices from the
space of `J` to that of `A`, where a map from grade `b` to grade `a` has degree `a - b`. Together
with `TauCeti.GradeZeroPart.kronecker` this gives the part of degree zero of such a space of maps.

## Attribution

Adapted from the inclusion used in `New.Seesaw.GradeZeroPart.hom` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC; also in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`).
-/

public section

noncomputable section

open TauCeti

namespace Matrix.Grading

variable {R ι X : Type*} [DecidableEq X] {m : ℕ}

/-- For a string of even length, the indices of grade zero are those of `X`. -/
theorem grade_eq_zero_iff_of_even [Zero R] [One R] [Neg R] {J : Matrix ι ι R} {N c : R}
    (Y : J.Grading X m N c) (hm : Even m) {i : ι} :
    Y.grade i = 0 ↔ ∃ x, Y.indexEquiv.symm (.inl x) = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Y.grade_symm_inl x⟩
  obtain ⟨x | a, rfl⟩ := Y.indexEquiv.symm.surjective i
  · exact ⟨x, rfl⟩
  · rw [grade_def, Function.comp_apply, Equiv.apply_symm_apply, gradedGrade_inr_eq_zero_iff] at hi
    exact (a.ne_rev_of_even hm hi).elim

variable [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι] {J : Matrix ι ι R} {N c : R}

/-- For a grading of `J` with a string of even length, the basis vectors in `X` form the **part of
grade zero of `J⁻¹ᵀ`** for the negated grades, with Gram matrix `1`. -/
def invTransposeGradeZeroPart (Y : J.Grading X m N c) (hm : Even m) :
    GradeZeroPart J⁻¹ᵀ (1 : Matrix X X R) (fun i ↦ -Y.grade i) where
  ι := (1 : Matrix ι ι R).submatrix id (Y.indexEquiv.symm ∘ Sum.inl)
  nonempty_equiv := ⟨Equiv.ofBijective
    (fun x ↦ ⟨Y.indexEquiv.symm (.inl x), by simp⟩)
    ⟨fun x y h ↦ by simpa using h, fun ⟨i, hi⟩ ↦ by
      obtain ⟨x, rfl⟩ := (Y.grade_eq_zero_iff_of_even hm).1 (neg_eq_zero.1 hi)
      exact ⟨x, rfl⟩⟩⟩
  ι_apply_eq_zero a x ha := by
    rw [submatrix_apply, id, Function.comp_apply, one_apply_ne]
    rintro rfl
    simp at ha
  gram_ιι := by
    have hJ : IsUnit J := Y.isUnit_gram_iff.2 (.inl hm)
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_one_mul_mul_submatrix_one]
    ext x y
    rw [submatrix_apply, transpose_apply, Function.comp_apply, Function.comp_apply,
      ← Y.gram_mul_apply_symm_inl J⁻¹, mul_nonsing_inv _ ((isUnit_iff_isUnit_det J).1 hJ)]
    simp [Matrix.one_apply, eq_comm]
  pairsOppositeWeights := .of_apply_eq_zero fun a b hab ↦
    Y.inv_gram_apply_eq_zero_of_grade_add_ne_zero (by omega)

/-- The part of grade zero of `J⁻¹ᵀ` is included by the basis vectors in `X`. -/
@[simp]
theorem invTransposeGradeZeroPart_ι (Y : J.Grading X m N c) (hm : Even m) :
    (Y.invTransposeGradeZeroPart hm).ι =
      (1 : Matrix ι ι R).submatrix id (Y.indexEquiv.symm ∘ Sum.inl) :=
  (rfl)

end Matrix.Grading
