/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Commute.Units

/-!
# Images of units under monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For a homomorphism to an arbitrary monoid, the images of a unit and of its inverse are still
mutually inverse, and this file records two consequences for those images themselves, without
passing to `Units.map`.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `map_units_inv_eq_one_iff`: `f` sends `u⁻¹` to one exactly when it sends `u` to one.
* `map_units_mul_inv_cancel_left`: cancellation of `f u` against `f u⁻¹` in a longer product.
* `Function.Injective.eq_zero_of_map_unit_eq_zpow`: if an injective `f` sends a nonunit to a unit
  `v`, then no power `v ^ k` with `k ≠ 0` is the image of a unit.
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

/-- Let an injective monoid homomorphism `f` send a nonunit `a` to a unit `v`. If an integer power
`v ^ k` is the image of a unit, then `k = 0`. -/
theorem Function.Injective.eq_zero_of_map_unit_eq_zpow {f : F} (hf : Function.Injective f) {a : M}
    (ha : ¬IsUnit a) {v : Nˣ} (h : f a = v) {u : Mˣ} {k : ℤ} (hu : f u = ((v ^ k : Nˣ) : N)) :
    k = 0 := by
  have key {n : ℕ} {w : Mˣ} (hw : Units.map (f : M →* N) w = v ^ n) : n = 0 := by
    by_contra hn
    exact ha ((isUnit_pow_iff hn).1 ⟨w, hf (by simpa [h] using congrArg Units.val hw)⟩)
  replace hu : Units.map (f : M →* N) u = v ^ k := Units.ext hu
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp [key (hu.trans (zpow_natCast v n))]
  · simp [key (w := u⁻¹) (by rw [map_inv, hu, zpow_neg, inv_inv, zpow_natCast])]
