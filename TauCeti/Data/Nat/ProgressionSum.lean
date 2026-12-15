/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Linarith

/-!
# A bound for a sum of an arithmetic progression of natural numbers

The terms `n + (L - 1) (i + 1)` for `i < 4 L - 1` form an arithmetic progression. When
`2 L (L - 1) ≤ n`, each term is at most `2 n` on average, so the sum is at most `2 n (4 L - 1)`.

## Main results

* `Nat.sum_range_add_mul_succ_le`: `∑_{i < 4 L - 1} (n + (L - 1) (i + 1)) ≤ 2 n (4 L - 1)` when
  `2 L (L - 1) ≤ n`.
-/

public section

namespace Nat

open Finset

/-- The sum of `n + (L - 1) (i + 1)` over `i < 4 L - 1` is at most `2 n (4 L - 1)` when
`2 L (L - 1) ≤ n`. -/
theorem sum_range_add_mul_succ_le {n L : ℕ} (h : 2 * L * (L - 1) ≤ n) :
    ∑ i ∈ range (4 * L - 1), (n + (L - 1) * (i + 1)) ≤ 2 * n * (4 * L - 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have h4K : 4 * (K + 1) - 1 = 4 * K + 3 := by omega
  rw [h4K, Nat.add_sub_cancel] at *
  have g : (∑ i ∈ range (4 * K + 3), (i + 1)) * 2 = (4 * K + 4) * (4 * K + 3) := by
    have := sum_range_id_mul_two (4 * K + 3 + 1)
    rw [sum_range_succ'] at this
    simpa using this
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  nlinarith

end Nat
