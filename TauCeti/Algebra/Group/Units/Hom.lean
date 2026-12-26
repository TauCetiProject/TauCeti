/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom

/-!
# Integer powers of units under monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For an endomorphism of an arbitrary monoid it records that the powers of a fixed unit are fixed.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `TauCeti.map_units_zpow_of_map_eq`: a monoid endomorphism that fixes a unit fixes its integer
  powers.
-/

public section

/-- A monoid homomorphism to a division monoid commutes with integer powers of units. -/
@[to_additive (attr := simp) /-- An additive monoid homomorphism to a subtraction monoid commutes
with integer multiples of additive units. -/]
theorem map_units_zpow {F M α : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = f u ^ n :=
  ((f : M →* α).comp (Units.coeHom M)).map_zpow u n

/-- A monoid endomorphism that fixes a unit `u` fixes the integer powers of `u`. -/
@[to_additive /-- An additive monoid endomorphism that fixes an additive unit `u` fixes the integer
multiples of `u`. -/]
theorem TauCeti.map_units_zpow_of_map_eq {F M : Type*} [Monoid M] [FunLike F M M]
    [MonoidHomClass F M M] {σ : F} {u : Mˣ} (hu : σ u = u) (n : ℤ) : σ ↑(u ^ n) = ↑(u ^ n) := by
  have h : Units.map (σ : M →* M) u = u := Units.ext hu
  rw [← MonoidHom.coe_ofClass σ, ← Units.coe_map, map_zpow, h]
