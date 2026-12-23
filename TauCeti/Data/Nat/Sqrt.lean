/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Bounds for half of the integer square root

For a natural number `n`, the number `L = ⌊√n⌋ / 2 + 1` satisfies `2 L (L - 1) ≤ n < 4 L ^ 2`, so it
is of order `√n / 2` from both sides.

## Main results

* `Nat.two_mul_sqrt_div_two_add_one_mul_le`: `2 (⌊√n⌋ / 2 + 1) (⌊√n⌋ / 2) ≤ n`.
* `Nat.lt_four_mul_sqrt_div_two_add_one_sq`: `n < 4 (⌊√n⌋ / 2 + 1) ^ 2`.
-/

public section

namespace Nat

/-- With `L = ⌊√n⌋ / 2 + 1`, the product `2 L (L - 1)` is at most `n`. -/
theorem two_mul_sqrt_div_two_add_one_mul_le (n : ℕ) :
    2 * (sqrt n / 2 + 1) * (sqrt n / 2) ≤ n := by
  have hs : sqrt n * sqrt n ≤ n := sqrt_le n
  have h2 : 2 * (sqrt n / 2) ≤ sqrt n := Nat.mul_div_le _ _
  nlinarith [Nat.mul_le_mul h2 h2, Nat.le_mul_self (sqrt n / 2)]

/-- With `L = ⌊√n⌋ / 2 + 1`, the number `n` is less than `4 L ^ 2`. -/
theorem lt_four_mul_sqrt_div_two_add_one_sq (n : ℕ) : n < 4 * (sqrt n / 2 + 1) ^ 2 := by
  have hs : n < (sqrt n + 1) * (sqrt n + 1) := lt_succ_sqrt n
  have h1 : sqrt n + 1 ≤ 2 * (sqrt n / 2 + 1) := by omega
  nlinarith [Nat.mul_le_mul h1 h1]

end Nat
