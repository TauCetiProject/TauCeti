/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker

/-!
# Cuts along an idempotent of Kronecker products and inverse transposes

Let `e` be an idempotent of a commutative ring `A`. The cut `g ↦ e • g + (1 - e) • 1` of invertible
matrices along `e` (`IsIdempotentElem.cutGL`) commutes with the Kronecker product and with the
inverse transpose.

## Main results

* `IsIdempotentElem.cutGL_kroneckerHom`: the cut of `g ⊗ h` is the Kronecker product of the cuts.
* `IsIdempotentElem.cutGL_inverseTranspose`: the cut of `(g⁻¹)ᵀ` is the inverse transpose of the
  cut of `g`.
-/

public section

open Matrix Matrix.GeneralLinearGroup
open scoped Kronecker

namespace IsIdempotentElem

variable {A m n : Type*} [CommRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {e : A}

/-- The cut of `g ⊗ h` along an idempotent is the Kronecker product of the cuts. -/
@[simp]
theorem cutGL_kroneckerHom (he : IsIdempotentElem e) (p : GL m A × GL n A) :
    he.cutGL (kroneckerHom p) = kroneckerHom (he.cutGL p.1, he.cutGL p.2) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have h := he.eq
  simp only [val_cutGL, coe_kroneckerHom, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp only [h₁, h₂, and_self, and_true,
    and_false, ite_true, ite_false] <;> grind

/-- The cut of the inverse transpose of `g` along an idempotent is the inverse transpose of the
cut. -/
@[simp]
theorem cutGL_inverseTranspose (he : IsIdempotentElem e) (g : GL n A) :
    he.cutGL (inverseTranspose g) = inverseTranspose (he.cutGL g) := by
  ext : 1
  rw [coe_inverseTranspose, ← map_inv, val_cutGL, val_cutGL, coe_inverseTranspose,
    transpose_add, transpose_smul, transpose_smul, transpose_one]

end IsIdempotentElem
