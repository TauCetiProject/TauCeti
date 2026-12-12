/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block triangular inverses and graphs in `GL (m ⊕ k) R`

## Main results

* `Matrix.GeneralLinearGroup.toBlocks₂₁_inv_eq_zero_iff`: an invertible two-block matrix has zero
  lower-left block exactly when its inverse does.
* `Matrix.GeneralLinearGroup.toCols₁_toRows₂_inv_eq_neg_mul_iff`: the first columns `[u; v]` of
  `g` satisfy `v = X * u` exactly when the last rows `[w | z]` of `g⁻¹` satisfy `w = -(z * X)`.

## Provenance

Adapted from Tau Ceti PR #49185 by sqrt-of-2.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R m k : Type*} [CommRing R] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- An invertible block matrix is block upper triangular exactly when its inverse is. -/
@[simp]
theorem toBlocks₂₁_inv_eq_zero_iff (g : GL (m ⊕ k) R) :
    ((g : Matrix (m ⊕ k) (m ⊕ k) R)⁻¹).toBlocks₂₁ = 0 ↔
      (g : Matrix (m ⊕ k) (m ⊕ k) R).toBlocks₂₁ = 0 :=
  ⟨fun h ↦ by simpa using toBlocks₂₁_inv_eq_zero h, toBlocks₂₁_inv_eq_zero⟩

/-- The first columns `[u; v]` of `g` satisfy `v = X * u` exactly when the last rows `[w | z]`
of `g⁻¹` satisfy `w = -(z * X)`. -/
theorem toCols₁_toRows₂_inv_eq_neg_mul_iff (g : GL (m ⊕ k) R) (X : Matrix k m R) :
    (↑g⁻¹ : Matrix (m ⊕ k) (m ⊕ k) R).toRows₂.toCols₁ =
        -((↑g⁻¹ : Matrix (m ⊕ k) (m ⊕ k) R).toRows₂.toCols₂ * X) ↔
      (g : Matrix (m ⊕ k) (m ⊕ k) R).toCols₁.toRows₂ =
        X * (g : Matrix (m ⊕ k) (m ⊕ k) R).toCols₁.toRows₁ := by
  have h := toBlocks₂₁_inv_eq_zero_iff (lowerBlockGL (-X) * g)
  rw [← coe_units_inv, _root_.mul_inv_rev, lowerBlockGL_inv, neg_neg] at h
  simpa [toBlocks₂₁_mul, add_eq_zero_iff_eq_neg, neg_add_eq_sub, sub_eq_zero] using h

end Matrix.GeneralLinearGroup
