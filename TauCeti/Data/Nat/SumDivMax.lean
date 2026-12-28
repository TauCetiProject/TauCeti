/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.Nat.Totient.DivisorPhi
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Sums over pairs of distinct natural numbers divided by their maximum

This file evaluates or bounds two sums over the ordered pairs of distinct `a₁, a₂ ∈ [1, n]` in
which each term is divided by `max(a₁, a₂)`. Both summands are symmetric, so each sum is twice the
sum over the pairs `a < b`, where the maximum is `b`:

* `∑ (a₁ + a₂) / max(a₁, a₂) = 3 n (n - 1) / 2`, since `∑_{1 ≤ a < b} (a + b) / b = 3 (b - 1) / 2`;
* `∑ gcd(a₁, a₂) / max(a₁, a₂) ≤ 2 n log n`: by Pillai's identity
  `∑_{1 ≤ a < b} gcd(a, b) / b ≤ τ(b) - 1`, where `τ(b)` is the number of divisors of `b`, and
  `∑_{b ≤ n} τ(b) ≤ n (1 + log n)`.

## Main results

* `Nat.sum_sum_Icc_filter_ne_add_div_max_eq`: `∑ (a₁ + a₂) / max(a₁, a₂) = 3 n (n - 1) / 2` over
  the ordered pairs of distinct `a₁, a₂ ∈ [1, n]`.
* `Nat.sum_sum_Icc_filter_ne_gcd_div_max_le`: `∑ gcd(a₁, a₂) / max(a₁, a₂) ≤ 2 n log n` over the
  same pairs.
-/

public section

open Finset

namespace Nat

/-- For `b ≥ 1`, `∑_{1 ≤ a < b} (a + b) / b = 3 (b - 1) / 2`. -/
private theorem sum_Ico_add_div_eq {K : Type*} [Field K] [CharZero K] {b : ℕ} (hb : 1 ≤ b) :
    ∑ a ∈ Ico 1 b, (a + b : K) / b = 3 * (b - 1) / 2 := by
  have hb0 : (b : K) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  -- Gauss's sum `∑_{1 ≤ a < b} a = b (b - 1) / 2`.
  have hsum : ∑ a ∈ Ico 1 b, (a : K) = b * (b - 1) / 2 := by
    rw [← sum_range_natCast, range_eq_Ico, sum_eq_sum_Ico_succ_bot (a := 0) (by omega),
      Nat.cast_zero, zero_add]
  rw [← sum_div, sum_add_distrib, hsum, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hb,
    Nat.cast_one]
  field_simp
  ring

/-- For `b ∈ [1, n]`, the sum over the `a ∈ [1, n]` below `b` of `f a b / max(a, b)` is the sum
over `a ∈ [1, b)` of `f a b / b`. -/
private theorem sum_Icc_filter_lt_div_max_eq {K : Type*} [DivisionSemiring K] (f : ℕ → ℕ → K)
    {n b : ℕ} (hb : b ∈ Icc 1 n) :
    ∑ a ∈ Icc 1 n with a < b, f a b / (max a b : ℕ) = ∑ a ∈ Ico 1 b, f a b / b := by
  have hfilt : {a ∈ Icc 1 n | a < b} = Ico 1 b := by
    ext a
    simp only [mem_filter, mem_Icc, mem_Ico]
    have := mem_Icc.mp hb
    omega
  rw [hfilt]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [max_eq_right (mem_Ico.mp ha).2.le]

/-- Over the ordered pairs of distinct `a₁, a₂ ∈ [1, n]`,
`∑ (a₁ + a₂) / max(a₁, a₂) = 3 n (n - 1) / 2`: the pair `a < b` and its transpose contribute
`2 (a + b) / b`, and `∑_{1 ≤ a < b} (a + b) / b = 3 (b - 1) / 2`. -/
theorem sum_sum_Icc_filter_ne_add_div_max_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ a₁ ∈ Icc 1 n, ∑ a₂ ∈ Icc 1 n with a₂ ≠ a₁, (a₁ + a₂ : K) / max a₁ a₂ =
      3 * n * (n - 1) / 2 := by
  have hsum : ∑ b ∈ Icc 1 n, ((b : K) - 1) = n * (n - 1) / 2 := by
    rw [← sum_range_natCast, range_eq_Ico, ← Ico_add_one_right_eq_Icc, ← zero_add 1,
      ← sum_Ico_add']
    simp
  rw [TauCeti.sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt _ _
    fun i _ j _ ↦ by rw [add_comm, max_comm]]
  have hin (b : ℕ) (hb : b ∈ Icc 1 n) :
      ∑ a ∈ Icc 1 n with a < b, (a + b : K) / max a b = 3 * (b - 1) / 2 :=
    (sum_Icc_filter_lt_div_max_eq (fun a b ↦ (a + b : K)) hb).trans
      (sum_Ico_add_div_eq (mem_Icc.mp hb).1)
  rw [sum_congr rfl hin, nsmul_eq_mul, ← sum_div, ← mul_sum, hsum]
  push_cast
  ring

/-- Over the ordered pairs of distinct `a₁, a₂ ∈ [1, n]`,
`∑ gcd(a₁, a₂) / max(a₁, a₂) ≤ 2 n log n`: the pair `a < b` and its transpose contribute
`2 gcd(a, b) / b`, `∑_{1 ≤ a < b} gcd(a, b) / b ≤ τ(b) - 1`, and
`∑_{b ≤ n} τ(b) ≤ n (1 + log n)`. -/
theorem sum_sum_Icc_filter_ne_gcd_div_max_le (n : ℕ) :
    ∑ a₁ ∈ Icc 1 n, ∑ a₂ ∈ Icc 1 n with a₂ ≠ a₁, (gcd a₁ a₂ : ℝ) / max a₁ a₂ ≤
      2 * n * Real.log n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [TauCeti.sum_sum_filter_ne_eq_two_nsmul_sum_sum_filter_lt _ _
    fun i _ j _ ↦ by rw [gcd_comm, max_comm]]
  have hin (b : ℕ) (hb : b ∈ Icc 1 n) :
      ∑ a ∈ Icc 1 n with a < b, (gcd a b : ℝ) / max a b ≤ #b.divisors - 1 :=
    (sum_Icc_filter_lt_div_max_eq (fun a b ↦ (gcd a b : ℝ)) hb).trans_le
      (sum_Ico_gcd_div_le_card_divisors_sub_one (mem_Icc.mp hb).1)
  -- `∑_{b ≤ n} τ(b) ≤ n (1 + log n)`.
  have hτ : ∑ b ∈ Icc 1 n, (#b.divisors : ℝ) ≤ n * (1 + Real.log n) := by
    have h := ArithmeticFunction.sum_Ioc_sigma_zero_le_mul_one_add_log
      (Z := (n : ℝ)) (by exact_mod_cast hn)
    rw [Nat.floor_natCast] at h
    have hIcc : Icc 1 n = Ioc 0 n := by
      ext a
      simp only [mem_Icc, mem_Ioc]
      omega
    simpa only [hIcc, ArithmeticFunction.sigma_zero_apply] using h
  calc 2 • ∑ b ∈ Icc 1 n, ∑ a ∈ Icc 1 n with a < b, (gcd a b : ℝ) / max a b
      ≤ 2 • ∑ b ∈ Icc 1 n, ((#b.divisors : ℝ) - 1) := nsmul_le_nsmul_right (sum_le_sum hin) 2
    _ = 2 * (∑ b ∈ Icc 1 n, (#b.divisors : ℝ) - n) := by
        rw [nsmul_eq_mul, sum_sub_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right,
          nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    _ ≤ 2 * n * Real.log n := by linarith

end Nat
