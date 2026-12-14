/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Truncated Möbius divisor sums

Convolving the constant-one arithmetic function with `μ` truncated at `X` gives the
coefficients of the product of a Dirichlet series with its finite Möbius mollifier.
At indices up to `X` this is the full Möbius divisor sum: the unit term survives, but
all other terms cancel. The truncated coefficients are bounded by the divisor count.
-/

public section

open Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The arithmetic function `n ↦ ∑_{d ∣ n, d ≤ X} μ(d)`. -/
def truncatedMoebiusDivisorSum (X : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ ∑ d ∈ n.divisors with d ≤ X, μ d, by simp⟩

/-- The defining sum of `truncatedMoebiusDivisorSum`. -/
theorem truncatedMoebiusDivisorSum_apply (X n : ℕ) :
    truncatedMoebiusDivisorSum X n = ∑ d ∈ n.divisors with d ≤ X, μ d := (rfl)

/-- The truncated divisor sum agrees with the convolution unit for indices at most `X`. -/
theorem truncatedMoebiusDivisorSum_apply_of_le {X n : ℕ} (hn : n ≤ X) :
    truncatedMoebiusDivisorSum X n = (1 : ArithmeticFunction ℤ) n := by
  rw [truncatedMoebiusDivisorSum_apply, filter_true_of_mem fun _ hd ↦ (Nat.divisor_le hd).trans hn]
  rw [← coe_zeta_mul_apply (R := ℤ) (f := μ), coe_zeta_mul_moebius]

/-- The error at a cutoff is the sum of the omitted Möbius terms. -/
theorem sub_truncatedMoebiusDivisorSum_eq (X n : ℕ) :
    (1 : ArithmeticFunction ℤ) n - truncatedMoebiusDivisorSum X n =
      ∑ d ∈ n.divisors with X < d, μ d := by
  rw [sub_eq_iff_eq_add, add_comm, truncatedMoebiusDivisorSum_apply,
    ← coe_zeta_mul_moebius, coe_zeta_mul_apply]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ≤ X) (fun d ↦ μ d)).symm

/-- The truncation error is bounded by the number of divisors above the cutoff. -/
theorem abs_sub_truncatedMoebiusDivisorSum_le (X n : ℕ) :
    |(1 : ArithmeticFunction ℤ) n - truncatedMoebiusDivisorSum X n| ≤
      (#{d ∈ n.divisors | X < d} : ℤ) := by
  rw [sub_truncatedMoebiusDivisorSum_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := n.divisors.filter (X < ·)) (f := fun d ↦ |μ d|)
    (g := fun _ ↦ (1 : ℤ)) (fun _ _ ↦ abs_moebius_le_one)

/-- The absolute value of the truncated sum is bounded by the number of divisors, even at zero. -/
theorem abs_truncatedMoebiusDivisorSum_le (X n : ℕ) :
    |truncatedMoebiusDivisorSum X n| ≤ (n.divisors.card : ℤ) := by
  rw [truncatedMoebiusDivisorSum_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors with d ≤ X, |μ d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ n.divisors with d ≤ X, (1 : ℤ) := sum_le_sum fun _ _ ↦ abs_moebius_le_one
    _ ≤ _ := by
      simpa using Int.ofNat_le.mpr (card_le_card (filter_subset (· ≤ X) n.divisors))

end ArithmeticFunction
