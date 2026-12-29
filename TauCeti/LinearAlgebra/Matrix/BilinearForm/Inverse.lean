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
is alternating, for matrices over a commutative ring.

## Main results

* `Matrix.isAlt_toBilin'_inv_transpose`: the inverse transpose of an alternating Gram matrix is
  alternating.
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

end Matrix
