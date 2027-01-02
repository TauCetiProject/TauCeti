/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Group.Units.Hom

import Mathlib.Algebra.Group.Submonoid.Units

/-!
# Images of units under monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For a homomorphism to an arbitrary monoid, the images of a unit and of its inverse are still
mutually inverse, and this file records two consequences for those images themselves, without
passing to `Units.map`.

If a homomorphism `f` sends an element `a` to a unit, it sends all powers of `a` to units, and so it
restricts to a homomorphism from the powers of `a` to the units of the target.

## Main definitions

* `IsUnit.powersHom`: the homomorphism from the powers of `a` to units, for `f a` a unit.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `map_units_inv_eq_one_iff`: `f` sends `u⁻¹` to one exactly when it sends `u` to one.
* `map_units_mul_inv_cancel_left`: cancellation of `f u` against `f u⁻¹` in a longer product.
* `IsUnit.map_mem_powers`: `f` sends the powers of `a` to units if `f a` is a unit.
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

/-- If a monoid homomorphism sends `a` to a unit, it sends the powers of `a` to units. -/
theorem IsUnit.map_mem_powers {f : F} {a : M} (ha : IsUnit (f a)) (s : Submonoid.powers a) :
    IsUnit (f s) :=
  Submonoid.powers_le (P := (IsUnit.submonoid N).comap f).2 ha s.property

/-- The homomorphism from the powers of `a` to the units of `N` induced by a monoid homomorphism
`f : M → N` with `f a` a unit. -/
noncomputable def IsUnit.powersHom {f : F} {a : M} (ha : IsUnit (f a)) :
    Submonoid.powers a →* Nˣ :=
  IsUnit.liftRight ((f : M →* N).comp (Submonoid.powers a).subtype) ha.map_mem_powers

/-- `IsUnit.powersHom` is the restriction of the given homomorphism to the powers of `a`. -/
@[simp]
theorem IsUnit.coe_powersHom {f : F} {a : M} (ha : IsUnit (f a)) (s : Submonoid.powers a) :
    (ha.powersHom s : N) = f s :=
  IsUnit.coe_liftRight ((f : M →* N).comp (Submonoid.powers a).subtype) ha.map_mem_powers s
