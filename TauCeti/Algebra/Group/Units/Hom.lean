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
a unit to the inverse of its image. This file gives the same statement for all integer powers. If
homomorphisms `f` and `g` to an arbitrary monoid satisfy `f u = g v` for units `u` and `v`, then the
same holds for the integer powers of `u` and `v`.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `Units.map_val_zpow_eq_map_val_zpow`: if `f u = g v` for units `u` and `v`, then
  `f ↑(u ^ n) = g ↑(v ^ n)`.
-/

public section

/-- A monoid homomorphism to a division monoid commutes with integer powers of units. -/
@[to_additive (attr := simp) /-- An additive monoid homomorphism to a subtraction monoid commutes
with integer multiples of additive units. -/]
theorem map_units_zpow {F M α : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = f u ^ n :=
  ((f : M →* α).comp (Units.coeHom M)).map_zpow u n

/-- If two monoid homomorphisms `f` and `g` to the same monoid satisfy `f u = g v` for units `u` and
`v`, then `f ↑(u ^ n) = g ↑(v ^ n)` for all integers `n`. -/
@[to_additive /-- If two additive monoid homomorphisms `f` and `g` to the same additive monoid
satisfy `f u = g v` for additive units `u` and `v`, then `f ↑(n • u) = g ↑(n • v)` for all integers
`n`. -/]
theorem Units.map_val_zpow_eq_map_val_zpow {F G M N P : Type*} [Monoid M] [Monoid N] [Monoid P]
    [FunLike F M P] [MonoidHomClass F M P] [FunLike G N P] [MonoidHomClass G N P] {f : F} {g : G}
    {u : Mˣ} {v : Nˣ} (h : f u = g v) (n : ℤ) : f ↑(u ^ n) = g ↑(v ^ n) := by
  have h' : Units.map (f : M →* P) u = Units.map (g : N →* P) v := Units.ext h
  simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass] using
    congrArg (fun w : Pˣ ↦ ((w ^ n : Pˣ) : P)) h'
