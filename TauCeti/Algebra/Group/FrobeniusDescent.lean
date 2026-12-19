/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Group

/-!
# Fixed points under a semilinear change of basis

These group identities characterize fixed points after a change of basis for a Frobenius map.

## Main results

* `TauCeti.fixed_changeOfBasis_iff`: the compatibility criterion for the transformed element.
* `TauCeti.mul_fixed_iff`: the fixed-point criterion for a product.

## References

* Fargues–Fontaine, §8.2.3, Definition 8.2.5, p. 236.
* Kedlaya, §§4.5.7–4.5.8, pp. 498–499.
-/

public section

namespace TauCeti

/-- If the two endomorphisms agree across `F` at `X` and both twisted invariance equations
hold at `X`, the transformed element is fixed exactly when the compatibility equation holds. -/
theorem fixed_changeOfBasis_iff {H : Type*} [Group H] (a a' F : H →* H) (C D X b : H)
    (hcompat : a (F X) = F (a' X)) (hC : C * a X = X) (hD : D * a' X = X) :
    a (X⁻¹ * b * F X) = X⁻¹ * b * F X ↔ C * a b = b * F D := by
  have e₁ := eq_inv_mul_of_mul_eq hC
  have e₂ : a (F X) = (F D)⁻¹ * F X := by
    rw [hcompat, eq_inv_mul_of_mul_eq hD, map_mul, map_inv]
  rw [map_mul, map_mul, map_inv, e₁, e₂]
  have he : (C⁻¹ * X)⁻¹ * a b * ((F D)⁻¹ * F X) =
      X⁻¹ * (C * a b * (F D)⁻¹) * F X := by group
  rw [he]
  constructor
  · intro h
    exact mul_inv_eq_iff_eq_mul.mp (mul_left_cancel (mul_right_cancel h))
  · intro h
    rw [mul_inv_eq_iff_eq_mul.mpr h]

/-- If `C * a X = X`, the product `X * Y` is twisted invariant exactly when `Y` is fixed. -/
theorem mul_fixed_iff {H : Type*} [LeftCancelMonoid H] (a : H →* H) (C X Y : H)
    (hX : C * a X = X) : C * a (X * Y) = X * Y ↔ a Y = Y := by
  rw [map_mul, ← mul_assoc, hX]
  exact mul_right_inj X

end TauCeti
