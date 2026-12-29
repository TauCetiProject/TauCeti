/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Semiconj.Defs
public import Mathlib.Algebra.Group.Units.Hom

/-!
# Units and monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For a homomorphism to an arbitrary monoid, the images of a unit and of its inverse are still
mutually inverse, and this file records two consequences for those images themselves, without
passing to `Units.map`.

The values of a monoid homomorphism `f` out of a group are units, with `f g⁻¹` inverse to `f g`
(`MonoidHom.toHomUnits`), although the target need not have an inverse operation. This file
evaluates the inverse of `f.toHomUnits g`, and rewrites conjugation by `f g` as a semiconjugation.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `map_units_inv_eq_one_iff`: `f` sends `u⁻¹` to one exactly when it sends `u` to one.
* `map_units_mul_inv_cancel_left`: cancellation of `f u` against `f u⁻¹` in a longer product.
* `MonoidHom.val_inv_toHomUnits`: `↑(f.toHomUnits g)⁻¹ = f g⁻¹`.
* `MonoidHom.conj_eq_iff_semiconjBy`: `f g * x * f g⁻¹ = y ↔ SemiconjBy (f g) x y`.
-/

public section

/-- A monoid homomorphism to a division monoid commutes with integer powers of units. -/
@[to_additive (attr := simp) /-- An additive monoid homomorphism to a subtraction monoid commutes
with integer multiples of additive units. -/]
theorem map_units_zpow {F M α : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = f u ^ n :=
  ((f : M →* α).comp (Units.coeHom M)).map_zpow u n

variable {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]

/-- A monoid homomorphism sends the inverse of a unit to one exactly when it sends the unit to
one. -/
@[simp]
theorem map_units_inv_eq_one_iff {f : F} {u : Mˣ} : f ↑u⁻¹ = 1 ↔ f ↑u = 1 := by
  have h : f ↑u⁻¹ * f ↑u = 1 := by rw [← map_mul, u.inv_mul, map_one]
  exact ⟨fun hu => by rwa [hu, one_mul] at h, fun hu => by rwa [hu, mul_one] at h⟩

/-- The image of a unit cancels against the image of its inverse. -/
theorem map_units_mul_inv_cancel_left (f : F) (u : Mˣ) (x : N) : f ↑u * (f ↑u⁻¹ * x) = x := by
  rw [← mul_assoc, ← map_mul, u.mul_inv, map_one, one_mul]

namespace MonoidHom

variable {G M : Type*} [Group G] [Monoid M]

/-- The inverse of the unit `f g` is `f g⁻¹`, for a monoid homomorphism `f` out of a group. -/
@[to_additive (attr := simp) /-- The negative of the additive unit `f g` is `f (-g)`, for an
additive monoid homomorphism `f` out of an additive group. -/]
theorem val_inv_toHomUnits (f : G →* M) (g : G) : (↑(f.toHomUnits g)⁻¹ : M) = f g⁻¹ := by
  rw [← map_inv, coe_toHomUnits]

/-- For a monoid homomorphism `f` out of a group, `y` is the conjugate of `x` by `f g` exactly when
`f g` semiconjugates `x` to `y`. -/
@[to_additive /-- For an additive monoid homomorphism `f` out of an additive group, `y` is the
conjugate of `x` by `f g` exactly when `f g` semiconjugates `x` to `y`. -/]
theorem conj_eq_iff_semiconjBy {f : G →* M} {g : G} {x y : M} :
    f g * x * f g⁻¹ = y ↔ SemiconjBy (f g) x y := by
  rw [← val_inv_toHomUnits, ← coe_toHomUnits f g, Units.mul_inv_eq_iff_eq_mul, SemiconjBy]

end MonoidHom
