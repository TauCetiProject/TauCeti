/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd double factorials

The odd double factorial `(2n - 1)‼ = 1 · 3 ⋯ (2n - 1)` is the `2n`-th moment of a standard
Gaussian. This file records eleven elementary facts about it:

* `Nat.odd_doubleFactorial_two_mul_sub_one`: `(2n - 1)‼` is odd;
* `Nat.factorial_two_mul_eq_mul_doubleFactorial`: `(2n)! = 2 ^ n n! (2n - 1)‼`;
* `Nat.factorial_two_mul_add_one_eq_mul_doubleFactorial`: `(2n + 1)! = 2 ^ n n! (2n + 1)‼`;
* `Nat.doubleFactorial_two_mul_add_sub_one`: `(2(n + m) - 1)‼` is `(2n - 1)‼` times the `m` odd
  numbers `2n + 1, …, 2(n + m) - 1`;
* `Nat.choose_two_mul_mul_doubleFactorial_le`: `C(2m, 2l) (2(m - l) - 1)‼ ≤ (2m - 1)‼ C(m, l)`;
* `Nat.doubleFactorial_two_mul_sub_one_le_pow`: `(2n - 1)‼ ≤ n ^ n`;
* `Nat.factorial_le_doubleFactorial_two_mul_sub_one`: `n! ≤ (2n - 1)‼`;
* `Nat.three_pow_mul_factorial_le_two_pow_mul_doubleFactorial`: `3 ^ n n! ≤ 2 ^ n (2n - 1)‼` for
  `n ≥ 5`;
* `Nat.doubleFactorial_two_mul_sub_one_mul_prod` splits off the largest `m` odd factors of
  `(2n - 1)‼` for `m ≤ n`;
* `Nat.choose_mul_doubleFactorial_succ` is the recurrence for the numbers `C(n, 2j) (2j - 1)‼` of
  involutions of `n` letters with `j` transpositions;
* `Nat.three_pow_sub_one_le_doubleFactorial_two_mul_sub_one`: `3 ^ (n - 1) ≤ (2n - 1)‼`.

The bound on `C(2m, 2l) (2(m - l) - 1)‼` compares the binomial expansion of `(x + y) ^ (2m)` with
that of `(x ^ 2 + y ^ 2) ^ m` when `y` is replaced by a variable with Gaussian even moments; it is
the inductive step of Khintchine's inequality with Gaussian constants. The bound `(2n - 1)‼ ≤ n ^ n`
converts those constants into the bound `m ^ m`. The splitting of `(2(n + m) - 1)‼` into
`(2n - 1)‼` and a product of consecutive odd numbers controls ratios of factorials `2`-adically.
The bound `3 ^ (n - 1) ≤ (2n - 1)‼` compares the Gaussian moments with the even moments
`3 ^ (n - 1)` of the sparse sign law.
-/

public section

namespace Nat

open scoped Nat

/-- `(2n)! = 2 ^ n n! (2n - 1)‼`: the even and odd factors of `(2n)!` separate. -/
theorem factorial_two_mul_eq_mul_doubleFactorial (n : ℕ) :
    (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  rcases n with _ | n
  · rfl
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, factorial_eq_mul_doubleFactorial,
    show 2 * n + 1 + 1 = 2 * (n + 1) by ring, doubleFactorial_two_mul,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- The odd double factorial `(2n - 1)‼` is odd. -/
theorem odd_doubleFactorial_two_mul_sub_one (n : ℕ) : Odd (2 * n - 1)‼ := by
  induction n with
  | zero => exact odd_one
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one]
    exact (odd_two_mul_add_one n).mul ih

/-- `(2n + 1)! = 2 ^ n n! (2n + 1)‼`: the even and odd factors of `(2n + 1)!` separate. -/
theorem factorial_two_mul_add_one_eq_mul_doubleFactorial (n : ℕ) :
    (2 * n + 1)! = 2 ^ n * n ! * (2 * n + 1)‼ := by
  rw [factorial_eq_mul_doubleFactorial, doubleFactorial_two_mul]
  ring

/-- `C(2m, 2l) (2(m - l) - 1)‼ ≤ (2m - 1)‼ C(m, l)`. For `l ≤ m`, multiplying out the factorials
turns this into `2 ^ l l! ≤ (2l)!`; for `m < l` the left side vanishes. -/
theorem choose_two_mul_mul_doubleFactorial_le (l m : ℕ) :
    (2 * m).choose (2 * l) * (2 * (m - l) - 1)‼ ≤ (2 * m - 1)‼ * m.choose l := by
  rcases lt_or_ge m l with h | h
  · simp [choose_eq_zero_of_lt (by omega : 2 * m < 2 * l)]
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  rw [Nat.add_sub_cancel_left]
  refine Nat.le_of_mul_le_mul_right (c := (2 * l)! * (2 ^ k * k !)) ?_
    (Nat.mul_pos (factorial_pos _) (Nat.mul_pos (pow_pos two_pos k) (factorial_pos _)))
  have hchoose : (2 * (l + k)).choose (2 * l) * (2 * l)! * (2 * k)! = (2 * (l + k))! := by
    rw [← choose_mul_factorial_mul_factorial (by omega : 2 * l ≤ 2 * (l + k)),
      show 2 * (l + k) - 2 * l = 2 * k by omega]
  calc (2 * (l + k)).choose (2 * l) * (2 * k - 1)‼ * ((2 * l)! * (2 ^ k * k !))
      = (2 * (l + k))! := by
        rw [← hchoose, factorial_two_mul_eq_mul_doubleFactorial k]
        ring
    _ = (2 * (l + k) - 1)‼ * (l + k).choose l * (2 ^ l * l !) * (2 ^ k * k !) := by
        have hc := choose_mul_factorial_mul_factorial h
        rw [Nat.add_sub_cancel_left] at hc
        rw [factorial_two_mul_eq_mul_doubleFactorial, ← hc, pow_add]
        ring
    _ ≤ (2 * (l + k) - 1)‼ * (l + k).choose l * (2 * l)! * (2 ^ k * k !) := by
        gcongr
        exact two_pow_mul_factorial_le_factorial_two_mul l
    _ = (2 * (l + k) - 1)‼ * (l + k).choose l * ((2 * l)! * (2 ^ k * k !)) := by ring

/-- `(2n - 1)‼ ≤ n ^ n`. -/
theorem doubleFactorial_two_mul_sub_one_le_pow (n : ℕ) : (2 * n - 1)‼ ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one]
    rcases n with _ | n
    · simp
    -- Bernoulli's inequality gives `2 (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 1)`.
    have htwo : 2 * (n + 1) ^ (n + 1) ≤ (n + 1 + 1) ^ (n + 1) := by
      have := pow_add_mul_le_add_pow_of_sq_nonneg (a := n + 1) (b := 1) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (n + 1)
      rw [Nat.add_sub_cancel, mul_one, Nat.cast_id] at this
      linarith [_root_.pow_succ' (n + 1) n]
    calc (2 * (n + 1) + 1) * (2 * (n + 1) - 1)‼ ≤ (2 * (n + 1) + 1) * (n + 1) ^ (n + 1) := by
          gcongr
      _ ≤ (n + 1 + 1) * (2 * (n + 1) ^ (n + 1)) := by nlinarith [Nat.zero_le ((n + 1) ^ (n + 1))]
      _ ≤ (n + 1 + 1) * (n + 1 + 1) ^ (n + 1) := by gcongr
      _ = (n + 1 + 1) ^ (n + 1 + 1) := by ring

/-- `n! ≤ (2n - 1)‼`. -/
theorem factorial_le_doubleFactorial_two_mul_sub_one (n : ℕ) : n ! ≤ (2 * n - 1)‼ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one, factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- `3 ^ n n! ≤ 2 ^ n (2n - 1)‼` for `n ≥ 5`: the factor `2n + 1` of `(2n + 1)‼` is at least
`(3 / 2) (n + 1)` once `n ≥ 1`, and the inequality holds at `n = 5`. It fails at `n = 4`. -/
theorem three_pow_mul_factorial_le_two_pow_mul_doubleFactorial {n : ℕ} (hn : 5 ≤ n) :
    3 ^ n * n ! ≤ 2 ^ n * (2 * n - 1)‼ := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, doubleFactorial_add_one, factorial_succ]
    calc 3 ^ (n + 1) * ((n + 1) * n !) = 3 * (n + 1) * (3 ^ n * n !) := by ring
      _ ≤ 2 * (2 * n + 1) * (2 ^ n * (2 * n - 1)‼) := Nat.mul_le_mul (by omega) ih
      _ = 2 ^ (n + 1) * ((2 * n + 1) * (2 * n - 1)‼) := by ring

/-- For `m ≤ n`, split the largest `m` odd factors from `(2n - 1)‼` in descending order. -/
theorem doubleFactorial_two_mul_sub_one_mul_prod {m n : ℕ} (hmn : m ≤ n) :
    (2 * (n - m) - 1)‼ * (∏ i ∈ Finset.range m, (2 * n - 2 * i - 1)) = (2 * n - 1)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (2 * (n - m) - 1)‼ =
        (2 * n - 2 * m - 1) * (2 * (n - (m + 1)) - 1)‼ := by
      rw [show 2 * (n - m) - 1 = 2 * (n - (m + 1)) + 1 by omega,
        Nat.doubleFactorial_add_one, show 2 * (n - (m + 1)) + 1 = 2 * n - 2 * m - 1 by omega]
    rw [Finset.prod_range_succ, ← ih (by omega), step]
    ac_rfl

/-- `(2(n + m) - 1)‼` is `(2n - 1)‼` times the next `m` odd numbers `2n + 1, …, 2(n + m) - 1`:
the ascending form of `Nat.doubleFactorial_two_mul_sub_one_mul_prod`. -/
theorem doubleFactorial_two_mul_add_sub_one (n m : ℕ) :
    (2 * (n + m) - 1)‼ = (2 * n - 1)‼ * ∏ k ∈ Finset.range m, (2 * (n + k) + 1) := by
  rw [← doubleFactorial_two_mul_sub_one_mul_prod (m := m) (n := n + m) (by omega),
    Nat.add_sub_cancel, ← Finset.prod_range_reflect]
  exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by have := Finset.mem_range.1 hk; omega)

/-- The numbers `C(n, 2j) (2j - 1)‼` of involutions of `n` letters with `j` transpositions satisfy
the recurrence obtained by removing the last letter, together with its partner if it has one. -/
theorem choose_mul_doubleFactorial_succ (n j : ℕ) :
    (n + 2).choose (2 * (j + 1)) * (2 * (j + 1) - 1)‼ =
      (n + 1).choose (2 * (j + 1)) * (2 * (j + 1) - 1)‼ +
        (n + 1) * (n.choose (2 * j) * (2 * j - 1)‼) := by
  have h₁ : (n + 1).choose (2 * j + 1) * (2 * j + 1) = (n + 1) * n.choose (2 * j) :=
    (add_one_mul_choose_eq n (2 * j)).symm
  have h₂ : (2 * j + 1)‼ = (2 * j + 1) * (2 * j - 1)‼ := doubleFactorial_add_one _
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
    choose_succ_succ' (n + 1), h₂]
  linear_combination (2 * j - 1)‼ * h₁

/-- `3 ^ (n - 1) ≤ (2n - 1)‼`. For `n ≥ 1` this compares the `2n`-th moment of the sparse sign law
with that of the standard Gaussian law. -/
theorem three_pow_sub_one_le_doubleFactorial_two_mul_sub_one (n : ℕ) :
    3 ^ (n - 1) ≤ (2 * n - 1)‼ := by
  rcases n with _ | m
  · simp
  -- Each factor `2k + 1` of `(2m + 1)‼` with `k ≥ 1` is at least `3`.
  have hm : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hm, Nat.add_sub_cancel, doubleFactorial_eq_prod_odd]
  simpa using Finset.pow_card_le_prod (Finset.range m) _ 3 fun i _ ↦ by omega

end Nat
