/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Dobiński's formula

Expanding a power in falling factorials expresses the associated exponential series as an
exponential times a Touchard polynomial. At one this gives Dobiński's formula for Bell numbers
(`Real.hasSum_natCast_pow_div_factorial`).

## References

* L. Comtet, *Advanced Combinatorics*, Theorem 5.4A, [4d], p. 210.
* T. Mansour, M. Schork, *Commutation Relations, Normal Ordering, and Stirling Numbers*,
  Theorems 3.20 and 3.29(4).
-/

public section

open Finset

namespace Real

/-- The exponential generating function of the falling factorial of order `k`. -/
theorem hasSum_descFactorial_mul_pow_div_factorial (k : ℕ) (r : ℝ) :
    HasSum (fun j : ℕ ↦ (j.descFactorial k : ℝ) * r ^ j / j.factorial) (r ^ k * exp r) := by
  rw [← hasSum_nat_add_iff' k, sum_eq_zero, sub_zero, exp_eq_exp_ℝ]
  · refine ((NormedSpace.expSeries_div_hasSum_exp r).mul_left (r ^ k)).congr_fun fun j ↦ ?_
    have h : (j.factorial : ℝ) * (j + k).descFactorial k = (j + k).factorial := by
      exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k j) :
        j.factorial * (j + k).descFactorial k = (j + k).factorial)
    rw [pow_add, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity), ← h]
    ring
  · exact fun j hj ↦ by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hj)]

/-- Dobiński's formula in its Touchard-polynomial form, valid also for negative `r`. -/
theorem hasSum_pow_mul_pow_div_factorial (n : ℕ) (r : ℝ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) ^ n * r ^ j / j.factorial)
      (exp r * ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * r ^ k) := by
  rw [mul_comm, sum_mul]
  simpa only [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.cast_sum,
    Nat.cast_mul, div_eq_mul_inv, sum_mul, mul_assoc] using
    hasSum_sum (s := range (n + 1)) fun k _ ↦
      (hasSum_descFactorial_mul_pow_div_factorial k r).mul_left (Nat.stirlingSecond n k : ℝ)

/-- Dobiński's formula for the `n`-th Bell number, including `n = 0` with `0 ^ 0 = 1`. -/
theorem hasSum_natCast_pow_div_factorial (n : ℕ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) ^ n / j.factorial) (exp 1 * Nat.bell n) := by
  simpa [Nat.bell_eq_sum_stirlingSecond] using hasSum_pow_mul_pow_div_factorial n 1

end Real
