/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Inverse Gram matrices of alternating forms

If `G` is the Gram matrix of a nondegenerate bilinear form in a basis, then `(G⁻¹)ᵀ` is the Gram
matrix of the dual form in the dual basis. This file shows that the dual form of an alternating form
is alternating, for matrices over a commutative ring. The same holds for `G⁻¹`, which is then
`-(G⁻¹)ᵀ`.

## Main results

* `Matrix.isAlt_toBilin'_inv_transpose`: the inverse transpose of an alternating Gram matrix is
  alternating.
* `Matrix.isAlt_toBilin'_inv_iff`: an invertible matrix is alternating exactly when its inverse is.
* `Matrix.nondegenerate_toBilin'_inv`: the form of the inverse of an invertible matrix is
  nondegenerate.
-/

public section

namespace Matrix

/-- The dual form of an alternating form is alternating, on Gram matrices. For a singular `G` the
inverse is zero by convention. -/
theorem isAlt_toBilin'_inv_transpose {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {G : Matrix I I R} (h : G.toBilin'.IsAlt) : G⁻¹ᵀ.toBilin'.IsAlt := by
  by_cases hG : IsUnit G.det
  · have h' := isAlt_toBilin'_transpose_mul_mul h G⁻¹
    rwa [Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.mul_one] at h'
  · simp [nonsing_inv_apply_not_isUnit G hG, LinearMap.BilinForm.isAlt_zero]

/-- The bilinear form of an invertible matrix is alternating exactly when that of its inverse is. -/
theorem isAlt_toBilin'_inv_iff {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {G : Matrix I I R} (hG : IsUnit G) : G⁻¹.toBilin'.IsAlt ↔ G.toBilin'.IsAlt := by
  have key {D : Matrix I I R} (h : D.toBilin'.IsAlt) : D⁻¹.toBilin'.IsAlt := by
    have h' := isAlt_toBilin'_inv_transpose h
    rw [← transpose_transpose D⁻¹, transpose_eq_neg_of_isAlt_toBilin' h', map_neg]
    exact LinearMap.BilinForm.isAlt_neg.mpr h'
  refine ⟨fun h ↦ ?_, key⟩
  simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hG)] using key h

/-- The bilinear form of the inverse of an invertible matrix over an integral domain is
nondegenerate. -/
theorem nondegenerate_toBilin'_inv {I R : Type*} [CommRing R] [IsDomain R] [DecidableEq I]
    [Fintype I] {G : Matrix I I R} (hG : IsUnit G) : G⁻¹.toBilin'.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    ((isUnit_iff_isUnit_det _).mp (isUnit_nonsing_inv_iff.mpr hG)).ne_zero

end Matrix
