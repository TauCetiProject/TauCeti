/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.Order.Units

/-!
# Even powers of integer units

Every unit of `ℤ` squares to one, so its even powers are all one.

## Main results

* `Int.units_pow_of_even`: `u ^ n = 1` for a unit `u` of `ℤ` and an even exponent `n`.
-/

public section

namespace Int

/-- An even power of a unit of `ℤ` is one. -/
theorem units_pow_of_even (u : ℤˣ) {n : ℕ} (hn : Even n) : u ^ n = 1 := by
  rw [units_pow_eq_pow_mod_two, Nat.even_iff.1 hn, pow_zero]

end Int
