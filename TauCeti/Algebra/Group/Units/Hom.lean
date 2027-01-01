/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Commute.Units
import TauCeti.Algebra.Group.Units.Basic

/-!
# Images of units under monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For a homomorphism to an arbitrary monoid, the images of a unit and of its inverse are still
mutually inverse, and this file records two consequences for those images themselves, without
passing to `Units.map`. If an injective homomorphism sends a nonunit `a` to a unit `v`, then no
nonzero integer power of `v` is the image of a unit.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `map_units_inv_eq_one_iff`: `f` sends `u⁻¹` to one exactly when it sends `u` to one.
* `map_units_mul_inv_cancel_left`: cancellation of `f u` against `f u⁻¹` in a longer product.
* `Function.Injective.eq_zero_of_map_eq_val_zpow`: a power `v ^ n` of the image `v` of a nonunit is
  the image of a unit only for `n = 0`, if the homomorphism is injective.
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

/-- Let an injective monoid homomorphism send a nonunit `a` to a unit `v`. An integer power of `v`
is the image of a unit only if the exponent is zero. -/
theorem Function.Injective.eq_zero_of_map_eq_val_zpow {f : F} (hf : Function.Injective f) {a : M}
    {v : Nˣ} (hv : f a = v) (ha : ¬IsUnit a) {b : M} (hb : IsUnit b) {n : ℤ}
    (h : f b = ↑(v ^ n)) : n = 0 := by
  have key (u : Mˣ) {k : ℤ} (hk : 0 ≤ k) (hu : f u = ↑(v ^ k)) : k = 0 := by
    have hua : (u : M) = a ^ k.toNat :=
      hf (hu.trans (TauCeti.map_pow_toNat_eq_val_zpow f hv hk).symm)
    have := (isUnit_pow_iff_of_not_isUnit ha).mp (hua ▸ u.isUnit)
    omega
  obtain ⟨u, rfl⟩ := hb
  rcases Int.le_total 0 n with hn | hn
  · exact key u hn h
  · exact Int.neg_eq_zero.mp
      (key u⁻¹ (Int.neg_nonneg.mpr hn) (by simpa using Units.map_val_zpow h (-1)))
