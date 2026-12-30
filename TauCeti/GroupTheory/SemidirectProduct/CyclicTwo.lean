/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.GroupTheory.GroupAction.Involution

/-!
# Semidirect products by the cyclic group of order two

Write `C₂ = Multiplicative (ZMod 2)` and `σ = ofAdd 1` for its generator. An action
`φ : C₂ →* MulAut N` is determined by the involution `θ = φ σ`, and in `N ⋊[φ] C₂` an element
`(n, σ)` squares to `(n θ(n), 1)`, so it is an involution exactly when `θ n = n⁻¹`
(`SemidirectProduct.sq_eq_one_iff_of_right_ne_one`).

For a commutative group `G`, inversion is such an involution, and `TauCeti.inversionAction G` is
the action of `C₂` on `G` whose generator acts by inversion. Its semidirect product
`G ⋊[inversionAction G] C₂` is the generalized dihedral group of `G`.

## Main results

* `SemidirectProduct.sq_eq_one_iff_of_right_ne_one`: `(n, σ)` is an involution of `N ⋊[φ] C₂`
  exactly when `φ σ n = n⁻¹`.
* `TauCeti.inversionAction`: the action of `C₂` on a commutative group by inversion.
-/

public section

open SemidirectProduct

namespace SemidirectProduct

variable {N : Type*} [Group N] {φ : Multiplicative (ZMod 2) →* MulAut N}

/-- An element of `N ⋊[φ] C₂` over the generator of `C₂` squares to the identity exactly when the
generator sends its normal coordinate to its inverse. -/
theorem sq_eq_one_iff_of_right_ne_one {x : N ⋊[φ] Multiplicative (ZMod 2)} (hx : x.right ≠ 1) :
    x ^ 2 = 1 ↔ φ (.ofAdd 1) x.left = x.left⁻¹ := by
  have hx : x.right = .ofAdd 1 := x.right.eq_one_or_eq_ofAdd_one.resolve_left hx
  rw [sq, SemidirectProduct.ext_iff, mul_left, mul_right, hx, one_left, one_right,
    TauCeti.ofAdd_one_mul_ofAdd_one, and_iff_left rfl, mul_eq_one_iff_inv_eq, eq_comm]

end SemidirectProduct

namespace TauCeti

variable (G : Type*) [CommGroup G]

/-- The action of `C₂` on a commutative group `G` whose generator acts by inversion. It is
`TauCeti.zpowMulAut` for the identification of `C₂` with `ℤˣ`. -/
noncomputable def inversionAction : Multiplicative (ZMod 2) →* MulAut G :=
  (zpowMulAut G).comp additiveIntUnitsAddEquiv.symm.toAddMonoidHom.toMultiplicativeLeft

/-- The generator of `C₂` acts by inversion. -/
@[simp]
theorem inversionAction_ofAdd_one : inversionAction G (.ofAdd 1) = MulEquiv.inv G := by
  have h : additiveIntUnitsAddEquiv.symm 1 = .ofMul (-1) := by simp [AddEquiv.symm_apply_eq]
  simp [inversionAction, h]

end TauCeti
