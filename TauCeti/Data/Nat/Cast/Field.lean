/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Int.Cast.Basic

/-!
# Cast of half an odd natural number minus one into a division ring

For an odd natural number `n`, the natural number `(n - 1)/2` (truncated subtraction and floor
division) is exact, so its cast into a division ring in which `2 ≠ 0` is `((n : K) - 1)/2`. For
instance, `(q - 1)/2` is the degree of the Paley graph of a field with `q` elements.

## Main results

* `Nat.cast_sub_one_div_two`: for odd `n`, `(((n - 1)/2 : ℕ) : K) = ((n : K) - 1)/2`.
-/

public section

namespace Nat

/-- For an odd natural number `n` and a division ring `K` in which `2 ≠ 0`, the cast of the
natural number `(n - 1)/2` is `((n : K) - 1)/2`. -/
theorem cast_sub_one_div_two {K : Type*} [DivisionRing K] [NeZero (2 : K)] {n : ℕ}
    (hn : n % 2 = 1) : (((n - 1) / 2 : ℕ) : K) = ((n : K) - 1) / 2 := by
  rw [Nat.cast_div (by omega) (by exact_mod_cast two_ne_zero), Nat.cast_sub (by omega),
    Nat.cast_one, Nat.cast_ofNat]

end Nat
