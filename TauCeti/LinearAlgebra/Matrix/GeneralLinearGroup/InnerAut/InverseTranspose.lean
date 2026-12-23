/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Conjugation by an inverse transpose

Conjugation `X ↦ (g⁻¹)ᵀ X gᵀ` by the inverse transpose of an invertible matrix `g` is conjugation
by `g` intertwined with transpose: it sends `X` to `(g Xᵀ g⁻¹)ᵀ`. This is the compatibility of the
adjoint action of `GLₙ` on `Mₙ(R)` with the automorphism `g ↦ (g⁻¹)ᵀ`, whose differential is
`X ↦ -Xᵀ`.

## Main results

* `Matrix.GeneralLinearGroup.innerAut_inverseTranspose_apply`: conjugation by `(g⁻¹)ᵀ` sends `X`
  to `(g Xᵀ g⁻¹)ᵀ`.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- Conjugation by the inverse transpose `(g⁻¹)ᵀ` is conjugation by `g` intertwined with
transpose: it sends `X` to `(g Xᵀ g⁻¹)ᵀ`. -/
theorem innerAut_inverseTranspose_apply (g : GL n R) (X : Matrix n n R) :
    innerAut (inverseTranspose g) X = (innerAut g Xᵀ)ᵀ := by
  simp [coe_inv_inverseTranspose, transpose_mul, Matrix.mul_assoc]

end Matrix.GeneralLinearGroup
