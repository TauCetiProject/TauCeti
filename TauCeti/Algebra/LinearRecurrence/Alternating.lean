/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.LinearRecurrence.Monotone

/-!
# The alternating rank-two recurrence

For integers `b` and `c`, `TauCeti.rankTwoDenom b c x₀ x₁` is the sequence with initial values
`x₀`, `x₁` satisfying

`d (n + 2) = (if Even n then b else c) * d (n + 1) - d n`,

which alternates the multipliers `b` and `c`. Along alternating mutations in two directions of a
cluster seed whose exchange matrix has entries `b` and `-c` (up to sign), the two coordinates of
the denominator vectors follow this recurrence. Stepping by four gives the constant-coefficient
recurrence `d (n + 4) = (b * c - 2) * d (n + 2) - d n`, so for `4 ≤ b * c` the results of
`TauCeti.Algebra.LinearRecurrence.Monotone` apply to the even and odd subsequences.

## Main results

* `TauCeti.rankTwoDenom_add_four`: the four-step constant-coefficient recurrence.
* `TauCeti.rankTwoDenom_first_pos` and `TauCeti.rankTwoDenom_second_nonneg`: positivity of the
  solutions starting from `(1, c)` and from `(0, 1)` when `4 ≤ b * c`.
* `TauCeti.strictMono_rankTwoDenom_second_odd`: the odd terms of the solution starting from
  `(0, 1)` are strictly increasing when `4 ≤ b * c`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §5.
-/

public section

namespace TauCeti

/-- The integer recurrence `d_{n+2} = (if Even n then b else c) * d_{n+1} - d_n` governing the
denominator vectors along alternating mutations in two directions. -/
def rankTwoDenom (b c x₀ x₁ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
    (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n

@[simp]
theorem rankTwoDenom_zero (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 0 = x₀ :=
  (rfl)

@[simp]
theorem rankTwoDenom_one (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 1 = x₁ :=
  (rfl)

@[simp]
theorem rankTwoDenom_add_two (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 2) =
      (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n :=
  (rfl)

/-- Stepping by four turns the alternating recurrence into a constant-coefficient linear
recurrence with multiplier `b * c - 2`. -/
theorem rankTwoDenom_add_four (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 4) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (n + 2) - rankTwoDenom b c x₀ x₁ n := by
  by_cases h : Even n <;> simp [rankTwoDenom_add_two, Nat.even_add_one, h] <;> ring

private theorem rankTwoDenom_even_step (b c x₀ x₁ : ℤ) (m : ℕ) :
    rankTwoDenom b c x₀ x₁ (2 * (m + 2)) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (2 * (m + 1)) - rankTwoDenom b c x₀ x₁ (2 * m) :=
  rankTwoDenom_add_four b c x₀ x₁ (2 * m)

private theorem rankTwoDenom_odd_step (b c x₀ x₁ : ℤ) (m : ℕ) :
    rankTwoDenom b c x₀ x₁ (2 * (m + 2) + 1) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (2 * (m + 1) + 1) -
        rankTwoDenom b c x₀ x₁ (2 * m + 1) :=
  rankTwoDenom_add_four b c x₀ x₁ (2 * m + 1)

/-- When `1 ≤ c` and `4 ≤ b * c`, the first coordinate of the rank-two denominator
recurrence stays strictly positive. -/
theorem rankTwoDenom_first_pos {b c : ℤ} (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ) :
    0 < rankTwoDenom b c 1 c n := by
  have _hb : 1 ≤ b := by nlinarith
  have h2 : rankTwoDenom b c 1 c 2 = b * c - 1 := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 1 c 3 = c * (b * c - 1) - c := by
    simp [rankTwoDenom, Nat.not_even_one]
  have heven : ∀ m, 0 ≤ rankTwoDenom b c 1 c (2 * m) ∧
      rankTwoDenom b c 1 c (2 * m) ≤ rankTwoDenom b c 1 c (2 * (m + 1)) :=
    nonneg_and_le_succ_of_linearRec₂ (by omega) zero_le_one
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; nlinarith)
      (rankTwoDenom_even_step b c 1 c)
  have hodd : ∀ m, 0 ≤ rankTwoDenom b c 1 c (2 * m + 1) ∧
      rankTwoDenom b c 1 c (2 * m + 1) ≤ rankTwoDenom b c 1 c (2 * (m + 1) + 1) :=
    nonneg_and_le_succ_of_linearRec₂ (by omega) (by simp; omega)
      (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; nlinarith)
      (rankTwoDenom_odd_step b c 1 c)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · induction m with
    | zero => simp
    | succ m ih => exact ih.trans_le (heven m).2
  · induction m with
    | zero => simp; omega
    | succ m ih => exact ih.trans_le (hodd m).2

/-- When `1 ≤ b` and `4 ≤ b * c`, the second coordinate of the rank-two denominator
recurrence stays nonnegative. -/
theorem rankTwoDenom_second_nonneg {b c : ℤ} (hb : 1 ≤ b) (hbc : 4 ≤ b * c)
    (n : ℕ) : 0 ≤ rankTwoDenom b c 0 1 n := by
  have h2 : rankTwoDenom b c 0 1 2 = b := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; omega)
      (rankTwoDenom_even_step b c 0 1) m).1
  · exact (nonneg_and_lt_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
      (rankTwoDenom_odd_step b c 0 1) m).1

/-- When `4 ≤ b * c`, the odd subsequence of the second denominator coordinate is strictly
increasing. -/
theorem strictMono_rankTwoDenom_second_odd {b c : ℤ} (hbc : 4 ≤ b * c) :
    StrictMono fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1) := by
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  have hstep := nonneg_and_lt_succ_of_linearRec₂
    (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
    (k := b * c - 2) (by omega) (by simp)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
    (rankTwoDenom_odd_step b c 0 1)
  exact strictMono_nat_of_lt_succ fun m ↦ (hstep m).2

end TauCeti
