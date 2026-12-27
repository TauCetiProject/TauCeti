/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.NatFactorial
import TauCeti.Algebra.Order.GroupWithZero.Pow

/-!
# Comparisons between Eulerian numbers of small descent number

Write `Aⱼ = TauCeti.eulerianNumber n j` for the Eulerian numbers of a fixed row `n`. This file
proves the following explicit inequalities between `n` and `A₁, …, A₇`:

* `(n - 1)² / 2 < A₁ - 1` for `n ≥ 3`, and `6 (n - 1) < A₁ - 1` for `n ≥ 5`;
* `9 (n - 1) ≤ A₁` for `n ≥ 6`, and `247 ≤ A₁` for `n ≥ 8`;
* `28 A₂ < 3 (A₁ - 1)²` and `n + 1 + (n - 1) A₁ / 2 < A₂` for `n ≥ 5`, `10 A₂ < A₁²` for
  `n ≥ 2`, and `27 A₂ < A₁²` for `n ≥ 11`;
* `78 n A₄ < (A₁ - 1)³` and `6 n A₄ < A₁² A₂` for `n ≥ 3`, `341 A₅ < A₁³` and `140 A₇ < A₁⁴`
  for `n ≥ 2`, and `100 A₆ < (A₂ - 1)²` for `n ≥ 4`;
* `(n - 1) A₁ / 2 + 4 A₃ / A₁ + 1 + √(2 A₅) + 1 < A₂` for `n ≥ 5`.

In particular all of them hold for `n ≥ 11`; each range is the exact range of validity except
three: that of `247 ≤ A₁`, which is the first `n` with `A(n, 1) ≥ 247`, that of `9 (n - 1) ≤ A₁`,
which fails for `2 ≤ n ≤ 5` but also holds trivially for `n ≤ 1`, where `n - 1 = 0`, and that of
`27 A₂ < A₁²`, which fails for `3 ≤ n ≤ 10` but also holds at `n = 2`, where `A₂ = 0`. These are
some of the comparisons between Eulerian numbers that Lawrence and Sawin use in their exclusion
of exterior-power realizations of an Eulerian row (Appendix B, Lemmas B.11–B.31). They use them
without proof, except `27 A₂ < A₁²`, which is their Lemma C.5; the others, for example those
they use only for `5 ≤ n ≤ 10` or `6 ≤ n ≤ 19`, are not proved here.
Statements with a quotient are stated with the denominator cleared, in `ℕ`; the one statement
with a square root is stated in `ℝ`.

## Main results

All declarations are in the namespace `TauCeti`.

* `sub_one_sq_lt_two_mul_eulerianNumber_one_right_sub_one`,
  `mul_sub_one_lt_eulerianNumber_one_right_sub_one`,
  `mul_sub_one_le_eulerianNumber_one_right`,
  `two_hundred_forty_seven_le_eulerianNumber_one_right`:
  comparisons of `A₁` with `n`.
* `mul_eulerianNumber_two_right_lt_mul_eulerianNumber_one_right_sub_one_sq`,
  `mul_eulerianNumber_two_right_lt_sq_eulerianNumber_one_right`,
  `twenty_seven_mul_eulerianNumber_two_right_lt_sq_eulerianNumber_one_right`,
  `add_mul_eulerianNumber_one_right_lt_two_mul_eulerianNumber_two_right`: comparisons of
  `A₂` with `A₁`.
* `mul_eulerianNumber_four_right_lt_eulerianNumber_one_right_sub_one_pow`,
  `mul_eulerianNumber_five_right_lt_pow_eulerianNumber_one_right`,
  `mul_eulerianNumber_four_right_lt_sq_eulerianNumber_one_right_mul_eulerianNumber_two_right`,
  `mul_eulerianNumber_six_right_lt_eulerianNumber_two_right_sub_one_sq`,
  `mul_eulerianNumber_seven_right_lt_pow_eulerianNumber_one_right`: upper bounds on
  `A₄, …, A₇`.
* `sub_one_mul_eulerianNumber_one_right_div_two_add_sqrt_lt_eulerianNumber_two_right`: the
  comparison with `√(2 A₅)`.

## Implementation notes

Several of the comparisons are tight for moderate `n` (for instance `341 A₅ < A₁³` at `n = 14`,
`78 n A₄ < (A₁ - 1)³` at `n = 11`). For `n` beyond an explicit threshold, the closed form
`A₁ = 2ⁿ - n - 1`, the bounds `Aⱼ ≤ (j + 1)ⁿ` and `3ⁿ ≤ (n + 1) 2ⁿ + A₂` reduce each comparison to
an inequality between exponentials. Below the threshold the Eulerian numbers are evaluated exactly
by the alternating-sum formula `TauCeti.cast_eulerianNumber_eq_sum`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix B, Lemmas B.11–B.31, and Appendix C,
  Lemma C.5.
-/

public section

open Finset

namespace TauCeti

/-! ### Exponential bounds used for large `n`

For large `n` the comparisons of this file reduce to these inequalities between exponentials. -/

/-- `8 (n + 1) 2ⁿ ≤ 3ⁿ` for `n ≥ 12`. -/
private lemma eight_mul_add_one_mul_two_pow_le_three_pow {n : ℕ} (hn : 12 ≤ n) :
    8 * (n + 1) * 2 ^ n ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h : 16 * (m + 2) * 2 ^ m ≤ 24 * (m + 1) * 2 ^ m :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ, pow_succ]
    nlinarith

/-- `n 5ⁿ ≤ 3 · 2ⁿ 3ⁿ` (that is, `n 5ⁿ ≤ 3 · 6ⁿ`) for every `n`. -/
private lemma mul_five_pow_le_three_mul_two_pow_mul_three_pow (n : ℕ) :
    n * 5 ^ n ≤ 3 * (2 ^ n * 3 ^ n) := by
  rcases lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : 5 * (m + 1) * 5 ^ m ≤ 6 * m * 5 ^ m := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith

/-! ### Bounds on `A₁` and `A₂` for large `n` -/

/-- `7 · 2ⁿ ≤ 8 (A₁ - 1)` for `n ≥ 6`. -/
private lemma seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right_sub_one {n : ℕ} (hn : 6 ≤ n) :
    7 * 2 ^ n ≤ 8 * (eulerianNumber n 1 - 1) := by
  have h2 : 8 * (n + 2) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m _ ih => rw [pow_succ]; omega
  have h1 := eulerianNumber_one_right_add_add_one n
  omega

/-- `7 · 3ⁿ ≤ 8 A₂` for `n ≥ 12`. -/
private lemma seven_mul_three_pow_le_eight_mul_eulerianNumber_two_right {n : ℕ} (hn : 12 ≤ n) :
    7 * 3 ^ n ≤ 8 * eulerianNumber n 2 := by
  have h1 := add_one_pow_le_add_eulerianNumber n 2
  have h2 := eight_mul_add_one_mul_two_pow_le_three_pow hn
  norm_num at h1
  nlinarith

/-! ### Comparisons of `A₁` with `n` -/

/-- `(n - 1)² / 2 < A(n, 1) - 1` for `n ≥ 3`, with the denominator cleared. It fails at
`n = 2`. -/
theorem sub_one_sq_lt_two_mul_eulerianNumber_one_right_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (n - 1) ^ 2 < 2 * (eulerianNumber n 1 - 1) := by
  rcases le_or_gt n 4 with h | h
  · rw [eulerianNumber_one_right]
    interval_cases n <;> norm_num
  replace hn : 5 ≤ n := h
  clear h
  have h2 : n ^ 2 + 5 < 2 * 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ 2]; nlinarith
  have h1 := eulerianNumber_one_right_add_add_one n
  have h3 : (n - 1) ^ 2 + 2 * n = n ^ 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

/-- `6 (n - 1) < A(n, 1) - 1` for `n ≥ 5`. -/
theorem mul_sub_one_lt_eulerianNumber_one_right_sub_one {n : ℕ} (hn : 5 ≤ n) :
    6 * (n - 1) < eulerianNumber n 1 - 1 := by
  have h2 : 7 * n < 2 ^ n + 4 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have h1 := eulerianNumber_one_right_add_add_one n
  omega

/-- `9 (n - 1) ≤ A(n, 1)` for `n ≥ 6`. It fails for `2 ≤ n ≤ 5` and holds trivially for
`n ≤ 1`. -/
theorem mul_sub_one_le_eulerianNumber_one_right {n : ℕ} (hn : 6 ≤ n) :
    9 * (n - 1) ≤ eulerianNumber n 1 := by
  have h2 : 10 * n ≤ 2 ^ n + 8 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have h1 := eulerianNumber_one_right_add_add_one n
  omega

/-- `247 ≤ A(n, 1)` for `n ≥ 8`, with equality at `n = 8`. -/
theorem two_hundred_forty_seven_le_eulerianNumber_one_right {n : ℕ} (hn : 8 ≤ n) :
    247 ≤ eulerianNumber n 1 := by
  have h2 : n + 248 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have h1 := eulerianNumber_one_right_add_add_one n
  omega

/-! ### Comparisons of `A₂` with `A₁` -/

/-- `28 A(n, 2) < 3 (A(n, 1) - 1)²` for `n ≥ 5`. -/
theorem mul_eulerianNumber_two_right_lt_mul_eulerianNumber_one_right_sub_one_sq {n : ℕ}
    (hn : 5 ≤ n) :
    28 * eulerianNumber n 2 < 3 * (eulerianNumber n 1 - 1) ^ 2 := by
  rcases le_or_gt n 8 with h | h
  · have h1 : 1 ≤ eulerianNumber n 1 := eulerianNumber_pos_of_lt (by omega)
    zify [h1]
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right_sub_one (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 2
    have hP : 1792 * 3 ^ n < 147 * (2 ^ n * 2 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 9) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    have hsq := Nat.mul_le_mul hb hb
    norm_num at hA
    nlinarith

/-- `10 A(n, 2) < A(n, 1)²` for `n ≥ 2`. -/
theorem mul_eulerianNumber_two_right_lt_sq_eulerianNumber_one_right {n : ℕ} (hn : 2 ≤ n) :
    10 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2 := by
  rcases le_or_gt n 8 with h | h
  · zify
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 2
    have hP : 640 * 3 ^ n < 49 * (2 ^ n * 2 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 9) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    have hsq := Nat.mul_le_mul hb' hb'
    norm_num at hA
    nlinarith

/-- `27 A(n, 2) < A(n, 1)²` for `n ≥ 11` (Lawrence–Sawin, Lemma C.5). It fails for
`3 ≤ n ≤ 10`, for instance `27 A(10, 2) = 1291680 > 1026169 = A(10, 1)²`. -/
theorem twenty_seven_mul_eulerianNumber_two_right_lt_sq_eulerianNumber_one_right {n : ℕ}
    (hn : 11 ≤ n) : 27 * eulerianNumber n 2 < eulerianNumber n 1 ^ 2 := by
  rcases le_or_gt n 12 with h | h
  · zify
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 2
    have hP : 1728 * 3 ^ n < 49 * (2 ^ n * 2 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 13) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    have hsq := Nat.mul_le_mul hb' hb'
    norm_num at hA
    nlinarith

/-- `n + 1 + (n - 1) A(n, 1) / 2 < A(n, 2)` for `n ≥ 5`, with the denominator cleared. -/
theorem add_mul_eulerianNumber_one_right_lt_two_mul_eulerianNumber_two_right {n : ℕ} (hn : 5 ≤ n) :
    2 * (n + 1) + (n - 1) * eulerianNumber n 1 < 2 * eulerianNumber n 2 := by
  rcases le_or_gt n 11 with h | h
  · zify [show 1 ≤ n by omega]
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have h1 := eulerianNumber_one_right_add_add_one n
    have h2 := add_one_pow_le_add_eulerianNumber n 2
    have h3 := eight_mul_add_one_mul_two_pow_le_three_pow (n := n) (by omega)
    have h4 : (n - 1) * eulerianNumber n 1 ≤ (n + 1) * 2 ^ n :=
      Nat.mul_le_mul (by omega) (by omega)
    have h5 : 2 * (n + 1) ≤ 2 * (n + 1) * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at h2
    nlinarith

/-! ### Upper bounds on `A₄, …, A₇` -/

/-- `78 n A(n, 4) < (A(n, 1) - 1)³` for `n ≥ 3`. -/
theorem mul_eulerianNumber_four_right_lt_eulerianNumber_one_right_sub_one_pow {n : ℕ} (hn : 3 ≤ n) :
    78 * n * eulerianNumber n 4 < (eulerianNumber n 1 - 1) ^ 3 := by
  rcases le_or_gt n 20 with h | h
  · have h1 : 1 ≤ eulerianNumber n 1 := eulerianNumber_pos_of_lt (by omega)
    zify [h1]
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right_sub_one (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 4
    have h5 := mul_five_pow_le_three_mul_two_pow_mul_three_pow n
    have hP' : 119808 * 3 ^ n < 343 * (2 ^ n * 2 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 21) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    norm_num at hA
    set X := 2 ^ n
    set Y := 3 ^ n
    set b := eulerianNumber n 1 - 1
    have hX : 0 < X := by positivity
    have hcube : 343 * X ^ 3 ≤ 512 * b ^ 3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hb hb) hb
      nlinarith
    replace hP' := Nat.mul_lt_mul_of_pos_left hP' hX
    have hA' : 78 * n * eulerianNumber n 4 ≤ 234 * (X * Y) := by
      have := Nat.mul_le_mul_left (78 * n) hA
      nlinarith
    nlinarith

/-- `341 A(n, 5) < A(n, 1)³` for `n ≥ 2`. -/
theorem mul_eulerianNumber_five_right_lt_pow_eulerianNumber_one_right {n : ℕ} (hn : 2 ≤ n) :
    341 * eulerianNumber n 5 < eulerianNumber n 1 ^ 3 := by
  rcases le_or_gt n 21 with h | h
  · zify
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 5
    have hP' : 174592 * 3 ^ n < 343 * (2 ^ n * 2 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 22) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    have h6 : (5 + 1) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    rw [h6] at hA
    set X := 2 ^ n
    set Y := 3 ^ n
    have hX : 0 < X := by positivity
    have hcube : 343 * X ^ 3 ≤ 512 * eulerianNumber n 1 ^ 3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hb' hb') hb'
      nlinarith
    replace hP' := Nat.mul_lt_mul_of_pos_left hP' hX
    nlinarith

/-- `6 n A(n, 4) < A(n, 1)² A(n, 2)` for `n ≥ 3`. -/
theorem mul_eulerianNumber_four_right_lt_sq_eulerianNumber_one_right_mul_eulerianNumber_two_right
    {n : ℕ} (hn : 3 ≤ n) :
    6 * n * eulerianNumber n 4 < eulerianNumber n 1 ^ 2 * eulerianNumber n 2 := by
  rcases le_or_gt n 11 with h | h
  · zify
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
    have hc := seven_mul_three_pow_le_eight_mul_eulerianNumber_two_right (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 4
    have h5 := mul_five_pow_le_three_mul_two_pow_mul_three_pow n
    have hX4096 : 4096 ≤ 2 ^ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ n)).trans' (by norm_num)
    norm_num at hA
    set X := 2 ^ n
    set Y := 3 ^ n
    have hsq := Nat.mul_le_mul (Nat.mul_le_mul hb' hb') hc
    have hA' : 6 * n * eulerianNumber n 4 ≤ 18 * (X * Y) := by
      have := Nat.mul_le_mul_left (6 * n) hA
      nlinarith
    have hY : 0 < X * Y := by positivity
    nlinarith

/-- `100 A(n, 6) < (A(n, 2) - 1)²` for `n ≥ 4`. -/
theorem mul_eulerianNumber_six_right_lt_eulerianNumber_two_right_sub_one_sq {n : ℕ} (hn : 4 ≤ n) :
    100 * eulerianNumber n 6 < (eulerianNumber n 2 - 1) ^ 2 := by
  rcases le_or_gt n 20 with h | h
  · have h1 : 1 ≤ eulerianNumber n 2 := eulerianNumber_pos_of_lt (by omega)
    zify [h1]
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have hc := seven_mul_three_pow_le_eight_mul_eulerianNumber_two_right (n := n) (by omega)
    have hA := eulerianNumber_le_add_one_pow n 6
    have hP : 1600 * 7 ^ n < 9 * (3 ^ n * 3 ^ n) := by
      rw [← mul_pow]
      exact mul_pow_lt_mul_pow_of_le (k := 21) (Nat.zero_le _) (Nat.zero_le _) (by norm_num)
        (by norm_num) h (by norm_num)
    have hY8 : 8 ≤ 3 ^ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ n)).trans' (by norm_num)
    norm_num at hA
    have hd : 6 * 3 ^ n ≤ 8 * (eulerianNumber n 2 - 1) := by omega
    have hsq := Nat.mul_le_mul hd hd
    nlinarith

/-- `140 A(n, 7) < A(n, 1)⁴` for `n ≥ 2`. -/
theorem mul_eulerianNumber_seven_right_lt_pow_eulerianNumber_one_right {n : ℕ} (hn : 2 ≤ n) :
    140 * eulerianNumber n 7 < eulerianNumber n 1 ^ 4 := by
  rcases le_or_gt n 7 with h | h
  · zify
    rw [cast_eulerianNumber_eq_sum, cast_eulerianNumber_eq_sum]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  replace hn : 8 ≤ n := h
  have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
  have hA := eulerianNumber_le_add_one_pow n 7
  have h8 : (7 + 1) ^ n = (2 ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hX256 : 256 ≤ 2 ^ n := (Nat.pow_le_pow_right (by norm_num) hn).trans' (by norm_num)
  rw [h8] at hA
  set X := 2 ^ n
  have h4 : 2401 * X ^ 4 ≤ 4096 * eulerianNumber n 1 ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hb' hb') (Nat.mul_le_mul hb' hb')
    nlinarith
  have hX3 : 0 < X ^ 3 := by positivity
  have := Nat.mul_le_mul_left (X ^ 3) hX256
  nlinarith

/-! ### The comparison involving `√(2 A₅)` -/

/-- The algebraic core of the comparison with `√(2 A₅)` for large `n`: if `A₁ ≤ X ≤ 8 A₁ / 7`,
`7 Y ≤ 8 A₂`, `A₃ ≤ X²`, `0 ≤ A₅ ≤ X Y` and `8 (n + 1) X ≤ Y` with `n ≥ 12` and `X ≥ 1`, then
`T = 2 A₁ A₂ - (n - 1) A₁² - 8 A₃ - 4 A₁` satisfies `0 < T` and `8 A₁² A₅ < T²`. -/
private lemma sqrt_comparison_of_bounds {n X Y a1 a2 a3 a5 : ℤ} (hn : 12 ≤ n) (hX : 1 ≤ X)
    (ha1 : a1 ≤ X) (ha1' : 7 * X ≤ 8 * a1) (ha2 : 7 * Y ≤ 8 * a2) (ha3 : a3 ≤ X * X)
    (ha5 : a5 ≤ X * Y) (ha5' : 0 ≤ a5) (hF : 8 * (n + 1) * X ≤ Y) :
    0 < 2 * a1 * a2 - (n - 1) * a1 ^ 2 - 8 * a3 - 4 * a1 ∧
      8 * a1 ^ 2 * a5 < (2 * a1 * a2 - (n - 1) * a1 ^ 2 - 8 * a3 - 4 * a1) ^ 2 := by
  have hX0 : 0 ≤ X := by linarith
  have ha1pos : 0 ≤ a1 := by linarith
  have hY0 : 0 ≤ Y := le_trans (mul_nonneg (by linarith) hX0) hF
  have h64 : 64 * X ≤ Y := by
    have e : (64 : ℤ) ≤ 8 * (n + 1) := by linarith
    exact (mul_le_mul_of_nonneg_right e hX0).trans hF
  -- `T ≥ X Y`, from `2 A₁ A₂ ≥ (7 / 4) A₁ Y`, `(n - 1) A₁² ≤ A₁ Y / 8`,
  -- `A₁ Y ≥ (7 / 8) X Y` and `8 A₃ + 4 A₁ ≤ 12 X² ≤ (12 / 64) X Y`.
  have s1 : a1 * (7 * Y) ≤ a1 * (8 * a2) := mul_le_mul_of_nonneg_left ha2 ha1pos
  have s2 : (n - 1) * a1 * a1 ≤ (n - 1) * a1 * X :=
    mul_le_mul_of_nonneg_left ha1 (mul_nonneg (by linarith) ha1pos)
  have s3 : a1 * (8 * (n - 1) * X) ≤ a1 * Y := mul_le_mul_of_nonneg_left (by linarith) ha1pos
  have s4 : 7 * X * Y ≤ 8 * a1 * Y := mul_le_mul_of_nonneg_right ha1' hY0
  have s5 : X * (64 * X) ≤ X * Y := mul_le_mul_of_nonneg_left h64 hX0
  have s6 : X ≤ X * X := le_mul_of_one_le_right hX0 hX
  have hT : X * Y ≤ 2 * a1 * a2 - (n - 1) * a1 ^ 2 - 8 * a3 - 4 * a1 := by linarith [ha3]
  have hXY : 0 < X * Y := by nlinarith
  refine ⟨by linarith, ?_⟩
  -- `8 A₁² A₅ ≤ 8 X³ Y < X² Y² ≤ T²`.
  have t1 : a1 ^ 2 * a5 ≤ (X * X) * (X * Y) := by
    have e : a1 ^ 2 ≤ X * X := by
      rw [sq]
      exact mul_le_mul ha1 ha1 ha1pos hX0
    exact mul_le_mul e ha5 ha5' (mul_nonneg hX0 hX0)
  have t2 : 8 * (X * X) * (X * Y) < (X * Y) ^ 2 := by
    have e := mul_lt_mul_of_pos_left (by linarith : 8 * X < Y)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith) : 0 < X * X * Y)
    linarith
  have t3 : (X * Y) ^ 2 ≤ (2 * a1 * a2 - (n - 1) * a1 ^ 2 - 8 * a3 - 4 * a1) ^ 2 :=
    pow_le_pow_left₀ hXY.le hT 2
  linarith

/-- The integer form of
`TauCeti.sub_one_mul_eulerianNumber_one_right_div_two_add_sqrt_lt_eulerianNumber_two_right`: with
`T = 2 A₁ A₂ - (n - 1) A₁² - 8 A₃ - 4 A₁`, both `0 < T` and `8 A₁² A₅ < T²` for `n ≥ 5`. -/
private lemma eulerianNumber_sqrt_comparison_int {n : ℕ} (hn : 5 ≤ n) :
    0 < 2 * (eulerianNumber n 1 : ℤ) * eulerianNumber n 2 -
        ((n : ℤ) - 1) * (eulerianNumber n 1 : ℤ) ^ 2 - 8 * eulerianNumber n 3 -
          4 * eulerianNumber n 1 ∧
      8 * (eulerianNumber n 1 : ℤ) ^ 2 * eulerianNumber n 5 <
        (2 * (eulerianNumber n 1 : ℤ) * eulerianNumber n 2 -
          ((n : ℤ) - 1) * (eulerianNumber n 1 : ℤ) ^ 2 - 8 * eulerianNumber n 3 -
            4 * eulerianNumber n 1) ^ 2 := by
  rcases le_or_gt n 11 with h | h
  · rw [cast_eulerianNumber_eq_sum n 1, cast_eulerianNumber_eq_sum n 2,
      cast_eulerianNumber_eq_sum n 3, cast_eulerianNumber_eq_sum n 5]
    interval_cases n <;> norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
  · have h1 := eulerianNumber_one_right_add_add_one n
    have hb' := seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (n := n) (by omega)
    have h3 := eulerianNumber_le_add_one_pow n 3
    have h5 := eulerianNumber_le_add_one_pow n 5
    rw [show (3 + 1) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num] at h3
    rw [show (5 + 1) ^ n = 2 ^ n * 3 ^ n by rw [← mul_pow]; norm_num] at h5
    refine sqrt_comparison_of_bounds (X := 2 ^ n) (Y := 3 ^ n) (by exact_mod_cast h)
      (by exact_mod_cast Nat.one_le_two_pow) (by exact_mod_cast (by omega : _ ≤ 2 ^ n))
      (by exact_mod_cast hb')
      (by exact_mod_cast seven_mul_three_pow_le_eight_mul_eulerianNumber_two_right (n := n) h)
      (by exact_mod_cast h3) (by exact_mod_cast h5) (by positivity) ?_
    exact_mod_cast eight_mul_add_one_mul_two_pow_le_three_pow (n := n) h

/-- `(n - 1) A(n, 1) / 2 + 4 A(n, 3) / A(n, 1) + 1 + √(2 A(n, 5)) + 1 < A(n, 2)` for `n ≥ 5`. -/
theorem sub_one_mul_eulerianNumber_one_right_div_two_add_sqrt_lt_eulerianNumber_two_right {n : ℕ}
    (hn : 5 ≤ n) :
    ((n : ℝ) - 1) * eulerianNumber n 1 / 2 + 4 * eulerianNumber n 3 / eulerianNumber n 1 + 1 +
        Real.sqrt (2 * eulerianNumber n 5) + 1 < eulerianNumber n 2 := by
  obtain ⟨hT, hT2⟩ := eulerianNumber_sqrt_comparison_int hn
  set T : ℤ := 2 * (eulerianNumber n 1 : ℤ) * eulerianNumber n 2 -
      ((n : ℤ) - 1) * (eulerianNumber n 1 : ℤ) ^ 2 - 8 * eulerianNumber n 3 -
        4 * eulerianNumber n 1 with hTdef
  have ha1 : (0 : ℝ) < eulerianNumber n 1 := by exact_mod_cast eulerianNumber_pos_of_lt (by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT2' : 8 * (eulerianNumber n 1 : ℝ) ^ 2 * eulerianNumber n 5 < (T : ℝ) ^ 2 := by
    exact_mod_cast hT2
  have hR : (eulerianNumber n 2 : ℝ) - (((n : ℝ) - 1) * eulerianNumber n 1 / 2 +
      4 * eulerianNumber n 3 / eulerianNumber n 1 + 2) = T / (2 * eulerianNumber n 1) := by
    rw [hTdef]
    push_cast
    field_simp
    ring
  have hsqrt : Real.sqrt (2 * eulerianNumber n 5) < T / (2 * eulerianNumber n 1) := by
    rw [Real.sqrt_lt' (div_pos hTpos (by positivity)), div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

end TauCeti
