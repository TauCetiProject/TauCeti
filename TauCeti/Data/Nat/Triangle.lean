/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Triangular numbers

The triangular numbers `m (m + 1) / 2` are strictly increasing in `m`, so each natural number is
the triangular number of at most one `m`. The product `k (n - k)` of two complementary parts of
`n` is at most the second binomial coefficient `n.choose 2`.

## Main results

* `Nat.strictMono_mul_succ_div_two`: `m ↦ m (m + 1) / 2` is strictly increasing.
* `Nat.mul_sub_le_choose_two`: `k * (n - k) ≤ n.choose 2`.
-/

public section

namespace Nat

/-- The triangular numbers `m (m + 1) / 2` are strictly increasing. -/
theorem strictMono_mul_succ_div_two : StrictMono fun m : ℕ ↦ m * (m + 1) / 2 := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  -- `(m + 2) (m + 1) / 2 = (m + 1) m / 2 + (m + 1)`
  have h := Nat.triangle_succ (m + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.mul_comm m (m + 1), Nat.mul_comm (m + 1) (m + 1 + 1)]
  omega

/-- Splitting `n` into two parts `k` and `n - k` gives a product at most `n.choose 2`. -/
theorem mul_sub_le_choose_two (k n : ℕ) : k * (n - k) ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  rcases le_or_gt k n with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, Nat.le_div_iff_mul_le (Nat.zero_lt_succ 1)]
    have h : 2 * (k * j) ≤ (k + j) * (k + j - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      -- `(k + j) (k + j - 1) = k (k - 1) + j (j - 1) + 2 k j`.
      have hsub : k + j - 1 = (k - 1) + j := by omega
      rw [hsub]
      zify [hk0, hj0]
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (k : ℤ) - 1) (by omega : (0 : ℤ) ≤ (j : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega : (0 : ℤ) ≤ (j : ℤ) - 1)]
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
    exact Nat.zero_le _

end Nat
