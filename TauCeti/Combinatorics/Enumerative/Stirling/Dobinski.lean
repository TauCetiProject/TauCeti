/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Analysis.SpecialFunctions.Exp.FallingFactorial

/-!
# Dobiński's formula

Expanding a power in falling factorials expresses the associated exponential series as an
exponential times a Touchard polynomial. At one this gives Dobiński's formula for Bell numbers
(`Nat.hasSum_natCast_pow_div_factorial`).

## References

* L. Comtet, *Advanced Combinatorics*, Theorem 5.4A, [4d], p. 210.
* T. Mansour, M. Schork, *Commutation Relations, Normal Ordering, and Stirling Numbers*,
  Theorems 3.20 and 3.29(4).
-/

public section

open Finset

namespace Real

/-- Dobiński's formula in its Touchard-polynomial form, valid also for negative `r`. -/
theorem hasSum_pow_mul_pow_div_factorial (r : ℝ) (n : ℕ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) ^ n * r ^ j / j.factorial)
      (exp r * ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * r ^ k) := by
  rw [mul_comm, sum_mul]
  simpa only [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.cast_sum,
    Nat.cast_mul, div_eq_mul_inv, sum_mul, mul_assoc] using
    hasSum_sum (s := range (n + 1)) fun k _ ↦
      (hasSum_descFactorial_mul_pow_div_factorial r k).mul_left (Nat.stirlingSecond n k : ℝ)

end Real

namespace Nat

/-- Dobiński's formula for the `n`-th Bell number, including `n = 0` with `0 ^ 0 = 1`. -/
theorem hasSum_natCast_pow_div_factorial (n : ℕ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) ^ n / j.factorial) (Real.exp 1 * n.bell) := by
  simpa [bell_eq_sum_stirlingSecond] using Real.hasSum_pow_mul_pow_div_factorial 1 n

end Nat
