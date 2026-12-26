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
For a homomorphism between arbitrary monoids that sends a unit `u` to a unit `v`, it records that the
powers of `u` are sent to the powers of `v`.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `TauCeti.map_units_zpow_of_map_eq`: a monoid homomorphism that sends a unit `u` to a unit `v` sends
  the integer powers of `u` to those of `v`.
-/

public section

/-- A monoid homomorphism to a division monoid commutes with integer powers of units. -/
@[to_additive (attr := simp) /-- An additive monoid homomorphism to a subtraction monoid commutes
with integer multiples of additive units. -/]
theorem map_units_zpow {F M α : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = f u ^ n :=
  ((f : M →* α).comp (Units.coeHom M)).map_zpow u n

/-- A monoid homomorphism that sends a unit `u` to a unit `v` sends the integer powers of `u` to
those of `v`. In particular an endomorphism that fixes a unit fixes its integer powers. -/
@[to_additive /-- An additive monoid homomorphism that sends an additive unit `u` to an additive unit
`v` sends the integer multiples of `u` to those of `v`. In particular an endomorphism that fixes an
additive unit fixes its integer multiples. -/]
theorem TauCeti.map_units_zpow_of_map_eq {F M N : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {f : F} {u : Mˣ} {v : Nˣ} (h : f u = v) (n : ℤ) :
    f ↑(u ^ n) = ↑(v ^ n) := by
  have h : Units.map (f : M →* N) u = v := Units.ext h
  rw [← MonoidHom.coe_ofClass f, ← Units.coe_map, map_zpow, h]
