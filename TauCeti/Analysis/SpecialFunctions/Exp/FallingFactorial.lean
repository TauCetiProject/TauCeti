/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Exponential generating function of falling factorials

The exponential generating function of the falling factorial of order `k` is `r ^ k * exp r`.
Shifting the index by `k` reduces the coefficients to those of the exponential series. This
identity supplies the falling-factorial expansion for Dobiński's formula and the factorial
moments of the Poisson distribution.
-/

public section

open Finset

namespace Real

/-- The exponential generating function of the falling factorial of order `k`. -/
theorem hasSum_descFactorial_mul_pow_div_factorial (r : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ ↦ (j.descFactorial k : ℝ) * r ^ j / j.factorial) (r ^ k * exp r) := by
  rw [← hasSum_nat_add_iff' k, sum_eq_zero, sub_zero, exp_eq_exp_ℝ]
  · refine ((NormedSpace.expSeries_div_hasSum_exp r).mul_left (r ^ k)).congr_fun fun j ↦ ?_
    have h : (j.factorial : ℝ) * (j + k).descFactorial k = (j + k).factorial := by
      exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k j) :
        j.factorial * (j + k).descFactorial k = (j + k).factorial)
    rw [pow_add, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity), ← h]
    ring
  · exact fun j hj ↦ by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hj)]

end Real
