/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame

/-!
# The grade-zero rows of the finite frame of a graded hermitian space

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E`, with a grading `Y`
of its Gram matrix by a definite block `X` and a string. This file defines the rows of the finite
frame `x_f` at the definite indices and computes their adjoint in terms of `x_f⁻¹`.

## Main definitions

* `TauCeti.FramedHermitianSpace.gradeZeroRows V Y`: the rows of the finite frame of `V` at the
  definite (grade-zero) basis indices of a grading `Y`.

## Main results

* `TauCeti.FramedHermitianSpace.conjTranspose_gradeZeroRows`: the adjoint of `gradeZeroRows` is
  the block of columns of the inverse finite frame at the definite indices.

## References

The definition and the adjoint identity are adapted from `New.Grading.gradeZeroRows` and
`New.Grading.conjTranspose_gradeZeroRows` in
`grh/src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace FramedHermitianSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {X : Type*} [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The rows of the finite frame `V.frame.2` at the definite (grade-zero) basis indices `X` of a
grading `Y`. -/
def gradeZeroRows : Matrix X ι 𝔸ᶠ[E] :=
  (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix (Y.indexEquiv.symm ∘ Sum.inl) id

/-- The grade-zero rows are the submatrix of the finite frame at the definite indices. -/
theorem gradeZeroRows_def : V.gradeZeroRows Y =
    (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]).submatrix (Y.indexEquiv.symm ∘ Sum.inl) id :=
  (rfl)

/-- The `(i, j)` entry of `gradeZeroRows` is the `(Y.indexEquiv.symm (.inl i), j)` entry of the
finite frame. -/
@[simp]
theorem gradeZeroRows_apply (i : X) (j : ι) :
    V.gradeZeroRows Y i j = (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) (Y.indexEquiv.symm (.inl i)) j :=
  (rfl)

/-- The conjugate transpose of the grade-zero rows of the finite frame consists of the columns of
the inverse finite frame at the definite indices `X`, because the Gram matrix is the identity on
`X`. -/
theorem conjTranspose_gradeZeroRows :
    (V.gradeZeroRows Y)ᴴ =
      (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]).submatrix id (Y.indexEquiv.symm ∘ Sum.inl) := by
  refine Matrix.ext fun j i ↦ ?_
  have h := congrFun (congrFun V.star_inv_frame_snd (Y.indexEquiv.symm (.inl i))) j
  have hmul := (Y.map (algebraMap E 𝔸ᶠ[E])).gram_mul_apply_symm_inl
    (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) i j
  rw [star_eq_conjTranspose, conjTranspose_apply] at h
  simp only [Matrix.Grading.map_indexEquiv] at hmul
  rw [hmul] at h
  have h' := congrArg star h
  simpa [conjTranspose_apply, submatrix_apply, gradeZeroRows_apply] using h'.symm

end FramedHermitianSpace

end TauCeti
