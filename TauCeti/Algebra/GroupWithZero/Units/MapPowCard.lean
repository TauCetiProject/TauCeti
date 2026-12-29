/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement

/-!
# Images of units of a finite group with zero are roots of unity

The units of a group with zero `L` with `q` elements, for instance a finite field, form a group of
order `q - 1`. So a monoid homomorphism `f : L → M`, for instance the inclusion of `L` in a larger
field, sends each unit to a `(q - 1)`-th root of unity.

## Main results

* `Units.map_val_pow_natCard_sub_one`: `f u ^ (Nat.card L - 1) = 1` for a unit `u` of `L`.
-/

public section

namespace Units

/-- A monoid homomorphism `f` out of a group with zero `L`, for instance a finite field, sends the
units of `L` to `(|L| - 1)`-th roots of unity. If `L` is infinite, the exponent is `0`. -/
theorem map_val_pow_natCard_sub_one {L M F : Type*} [GroupWithZero L] [Monoid M] [FunLike F L M]
    [MonoidHomClass F L M] (f : F) (u : Lˣ) : f u ^ (Nat.card L - 1) = 1 := by
  rw [← map_pow, ← val_pow_eq_pow_val, ← Nat.card_units, pow_card_eq_one', val_one, map_one]

end Units
