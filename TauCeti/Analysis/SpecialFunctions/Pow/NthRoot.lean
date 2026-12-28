/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Integer `n`-th roots against real powers

The integer part `Nat.nthRoot n a` of the `n`-th root of a natural number `a` is compared with the
real power `a ^ (1 / n)`.

## Main results

* `Nat.cast_nthRoot_le_rpow_inv`: `Nat.nthRoot n a ≤ a ^ (1 / n)`.
* `Nat.cast_nthRoot_factorial_mul_le`: `Nat.nthRoot n (n! * m) ≤ n * m ^ (1 / n)` for `n ≠ 0`.
* `Nat.sum_range_cast_nthRoot_factorial_mul_two_pow_le`: for `n ≠ 0`, the numbers
  `Nat.nthRoot n (n! * 2 ^ j)` with `j < J` sum to at most `3/2 * n ^ 2 * 2 ^ (J / n)`.
-/

public section

namespace Nat

/-- The integer part of the `n`-th root of a natural number `a` is at most the real number
`a ^ (1 / n)`. For `n = 0` both are `1`. -/
theorem cast_nthRoot_le_rpow_inv (n a : ℕ) : (nthRoot n a : ℝ) ≤ (a : ℝ) ^ (n⁻¹ : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Real.le_rpow_inv_iff_of_pos (cast_nonneg _) (cast_nonneg a) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast pow_nthRoot_le (Or.inl hn)

variable {n : ℕ}

/-- For `n ≠ 0`, the integer part of the `n`-th root of `n! * m` is at most `n * m ^ (1 / n)`. -/
theorem cast_nthRoot_factorial_mul_le (hn : n ≠ 0) (m : ℕ) :
    (nthRoot n (n ! * m) : ℝ) ≤ n * (m : ℝ) ^ (n⁻¹ : ℝ) :=
  calc (nthRoot n (n ! * m) : ℝ) ≤ ((n ! * m : ℕ) : ℝ) ^ (n⁻¹ : ℝ) := cast_nthRoot_le_rpow_inv n _
    _ ≤ ((n : ℝ) ^ n * m) ^ (n⁻¹ : ℝ) := by
      refine Real.rpow_le_rpow (cast_nonneg _) ?_ (by positivity)
      exact_mod_cast Nat.mul_le_mul_right m (factorial_le_pow n)
    _ = n * (m : ℝ) ^ (n⁻¹ : ℝ) := by
      rw [Real.mul_rpow (by positivity) (cast_nonneg m),
        Real.pow_rpow_inv_natCast (cast_nonneg n) hn]

/-- For `n ≠ 0`, the integer parts of the `n`-th roots of `n! * 2 ^ j` with `j < J` sum to at
most `3/2 * n ^ 2 * 2 ^ (J / n)`. -/
theorem sum_range_cast_nthRoot_factorial_mul_two_pow_le (hn : n ≠ 0) (J : ℕ) :
    ∑ j ∈ Finset.range J, (nthRoot n (n ! * 2 ^ j) : ℝ) ≤
      3 / 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((J : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hx : 1 < (2 : ℝ) ^ (n⁻¹ : ℝ) := Real.one_lt_rpow one_lt_two (inv_pos.2 hn0)
  have hlog : (n⁻¹ : ℝ) * (2 / 3) ≤ Real.log ((2 : ℝ) ^ (n⁻¹ : ℝ)) := by
    rw [Real.log_rpow two_pos]
    gcongr
    linarith [Real.log_two_gt_d9]
  calc ∑ j ∈ Finset.range J, (nthRoot n (n ! * 2 ^ j) : ℝ)
      ≤ ∑ j ∈ Finset.range J, n * ((2 : ℝ) ^ (n⁻¹ : ℝ)) ^ j := by
        refine Finset.sum_le_sum fun j _ => (cast_nthRoot_factorial_mul_le hn _).trans_eq ?_
        rw [cast_pow, cast_ofNat, Real.rpow_pow_comm zero_le_two]
    _ ≤ n * (((2 : ℝ) ^ (n⁻¹ : ℝ)) ^ J / ((n⁻¹ : ℝ) * (2 / 3))) := by
      rw [← Finset.mul_sum]
      gcongr
      exact (Real.geom_sum_le_pow_div_log hx J).trans (by gcongr)
    _ = 3 / 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((J : ℝ) / n) := by
      rw [← Real.rpow_mul_natCast zero_le_two, inv_mul_eq_div]
      field_simp

end Nat
