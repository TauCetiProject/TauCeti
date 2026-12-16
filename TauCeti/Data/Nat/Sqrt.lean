/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# A length between `√n / 2` and `√n / 2 + 1`

For every natural number `n`, the length `L = ⌊√n⌋ / 2 + 1` satisfies `2 L (L - 1) ≤ n` and
`n < 4 L ^ 2`. So `L` is of order `√n / 2` from both sides.

## Main results

* `Nat.exists_two_mul_mul_sub_one_le_and_lt_four_mul_mul`: some `L` satisfies `2 L (L - 1) ≤ n`
  and `n < 4 L L`.
-/

public section

namespace Nat

/-- The length `L = ⌊√n⌋ / 2 + 1` satisfies `2 L (L - 1) ≤ n` and `n < 4 L L`. -/
theorem exists_two_mul_mul_sub_one_le_and_lt_four_mul_mul (n : ℕ) :
    ∃ L, 2 * L * (L - 1) ≤ n ∧ n < 4 * L * L := by
  set s := Nat.sqrt n
  have hs2 : s * s ≤ n := Nat.sqrt_le n
  have hs3 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have h2s : 2 * (s / 2) ≤ s := by omega
  refine ⟨s / 2 + 1, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul h2s h2s, Nat.le_mul_self (s / 2)]
  · have hs1 : s + 1 ≤ 2 * (s / 2 + 1) := by omega
    have h := Nat.mul_self_le_mul_self hs1
    nlinarith

end Nat
