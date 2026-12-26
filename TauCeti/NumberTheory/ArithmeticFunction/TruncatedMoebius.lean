/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Truncated Möbius function and divisor sums

For a cutoff `z : ℕ`, the **truncated Möbius function** `ArithmeticFunction.truncMoebius z`
(`μ_z`) equals `μ(n)` for `n ≤ z` and `0` otherwise. Convolving the constant-one arithmetic
function `ζ` with `μ_z` gives `ArithmeticFunction.truncatedMoebiusDivisorSum z`, the coefficients
of the product of a Dirichlet series with its finite Möbius mollifier. At indices up to `z` this
is the full Möbius divisor sum: the unit term survives, while all other terms cancel. The
truncated divisor sums are bounded by the divisor count.

## Main definitions

* `ArithmeticFunction.truncatedMoebiusDivisorSum X`: the divisor sum `n ↦ ∑_{d ∣ n, d ≤ X} μ(d)`.
* `ArithmeticFunction.truncMoebius z`: the Möbius function truncated at `z`.

## Main results

* `ArithmeticFunction.truncatedMoebiusDivisorSum_apply_of_le`: `truncatedMoebiusDivisorSum X`
  agrees with `1` at indices `n ≤ X`.
* `ArithmeticFunction.abs_truncatedMoebiusDivisorSum_le`: `|truncatedMoebiusDivisorSum X n|` is
  at most the number of divisors of `n`.
* `ArithmeticFunction.zeta_mul_truncMoebius`: `ζ * truncMoebius z = truncatedMoebiusDivisorSum z`.
* `ArithmeticFunction.zeta_mul_truncMoebius_apply_of_le`: `(ζ * truncMoebius z) n = 1 n` for
  `n ≤ z` over any ring `R`.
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

/-- The absolute value of the truncated sum is bounded by the number of divisors, even at zero. -/
theorem abs_truncatedMoebiusDivisorSum_le (X n : ℕ) :
    |truncatedMoebiusDivisorSum X n| ≤ (n.divisors.card : ℤ) := by
  rw [truncatedMoebiusDivisorSum_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors with d ≤ X, |μ d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ n.divisors with d ≤ X, (1 : ℤ) := sum_le_sum fun _ _ ↦ abs_moebius_le_one
    _ ≤ _ := by
      simpa using Int.ofNat_le.mpr (card_le_card (filter_subset (· ≤ X) n.divisors))

/-- The Möbius function truncated at `z`: equal to `μ n` for `n ≤ z` and `0` for `z < n`. -/
def truncMoebius (z : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n ≤ z then μ n else 0, by simp⟩

/-- The defining formula of `truncMoebius`. -/
theorem truncMoebius_apply (z n : ℕ) :
    truncMoebius z n = if n ≤ z then μ n else 0 :=
  (rfl)

/-- For `n ≤ z`, `truncMoebius z` agrees with the Möbius function `μ`. -/
theorem truncMoebius_apply_of_le {z n : ℕ} (hn : n ≤ z) : truncMoebius z n = μ n := by
  rw [truncMoebius_apply, ite_eq_left hn]

/-- For `z < n`, `truncMoebius z` vanishes. -/
theorem truncMoebius_apply_of_gt {z n : ℕ} (hn : z < n) : truncMoebius z n = 0 := by
  rw [truncMoebius_apply, ite_eq_right hn.not_ge]

/-- Truncating the Möbius function at `0` gives the zero arithmetic function. -/
@[simp]
theorem truncMoebius_zero : truncMoebius 0 = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [truncMoebius_apply_of_gt (Nat.pos_of_ne_zero hn), zero_apply]

/-- At `n = 1`, `truncMoebius z 1` is `1` when `1 ≤ z` and `0` when `z = 0`. -/
theorem truncMoebius_apply_one (z : ℕ) : truncMoebius z 1 = if 1 ≤ z then 1 else 0 := by
  rw [truncMoebius_apply, moebius_apply_one]

/-- The truncated Möbius function is bounded in absolute value by `1`. -/
theorem abs_truncMoebius_le_one (z n : ℕ) : |truncMoebius z n| ≤ 1 := by
  rw [truncMoebius_apply]
  split_ifs
  · exact abs_moebius_le_one
  · simp

/-- Convolving `ζ` with `truncMoebius z` yields `truncatedMoebiusDivisorSum z`. -/
theorem zeta_mul_truncMoebius (z : ℕ) :
    (ζ : ArithmeticFunction ℤ) * truncMoebius z = truncatedMoebiusDivisorSum z := by
  ext n
  rw [coe_zeta_mul_apply, truncatedMoebiusDivisorSum_apply, sum_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [truncMoebius_apply]

/-- For `n ≤ z`, `(ζ * truncMoebius z) n = 1 n` over any ring `R`. -/
theorem zeta_mul_truncMoebius_apply_of_le {R : Type*} [Ring R] {z n : ℕ} (hn : n ≤ z) :
    ((ζ : ArithmeticFunction R) * (truncMoebius z : ArithmeticFunction R)) n =
      (1 : ArithmeticFunction R) n := by
  rw [← coe_coe, ← intCoe_mul, zeta_mul_truncMoebius, intCoe_apply,
    truncatedMoebiusDivisorSum_apply_of_le hn, ← intCoe_apply (R := R), intCoe_one]

end ArithmeticFunction
