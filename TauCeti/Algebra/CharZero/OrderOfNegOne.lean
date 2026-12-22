/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Defs

/-!
# The order of `-1` in a ring of characteristic zero

Mathlib's `Units.orderOf_neg_one` gives the order of `-1` among the units of a nontrivial ring as
`1` in characteristic `2` and `2` otherwise. In characteristic zero this is always `2`, for
instance among the units of the ring of integers of a number field.

## Main results

* `TauCeti.Units.orderOf_neg_one_of_charZero`: `-1` has order `2` in `Rˣ` when `R` has
  characteristic zero.
-/

public section

namespace TauCeti.Units

/-- In a ring of characteristic zero, `-1` has order `2` among the units. -/
theorem orderOf_neg_one_of_charZero {R : Type*} [Ring R] [CharZero R] :
    orderOf (-1 : Rˣ) = 2 := by
  simp [ringChar.eq_zero]

end TauCeti.Units
