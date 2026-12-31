/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Comparing `z ^ n` with `exp (n (z - 1))`

For `z` in the closed unit disc, `z ^ n` differs from `exp (n (z - 1))` by at most
`2 n ‖z - 1‖ ^ 2`. When `z` is the value at a point of the characteristic function of a law `μ`,
`exp (n (z - 1))` is the value of that of the compound Poisson law with jump measure `n μ`, and the
estimate compares a sum of `n` independent draws from `μ` with the sum of a Poisson number of them,
of mean `n`.

## Main results

* `Complex.norm_pow_sub_exp_natCast_mul_sub_one_le`: the estimate above.

## References

* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §24, where accompanying infinitely divisible laws are
  introduced.
-/

public section

namespace Complex

/-- For `‖z‖ ≤ 1`, the power `z ^ n` differs from `exp (n (z - 1))` by at most
`2 n ‖z - 1‖ ^ 2`. -/
theorem norm_pow_sub_exp_natCast_mul_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - exp (n * (z - 1))‖ ≤ 2 * n * ‖z - 1‖ ^ 2 := by
  have hexp : ‖exp (z - 1)‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff, sub_re, one_re, sub_nonpos]
    exact (re_le_norm z).trans hz
  have hpow := TauCeti.norm_pow_sub_pow_le hz hexp n
  rw [one_pow, mul_one, ← exp_natCast_mul] at hpow
  -- It remains to compare one factor `z` with `exp (z - 1)`.
  have hone : ‖z - exp (z - 1)‖ ≤ 2 * ‖z - 1‖ ^ 2 := by
    rcases le_or_gt ‖z - 1‖ 1 with h | h
    · have hquad := norm_exp_sub_one_sub_id_le h
      have hdiff : exp (z - 1) - z = exp (z - 1) - 1 - (z - 1) := by ring
      rw [norm_sub_rev, hdiff]
      linarith [sq_nonneg ‖z - 1‖]
    · nlinarith [norm_sub_le z (exp (z - 1))]
  calc ‖z ^ n - exp (n * (z - 1))‖ ≤ n * ‖z - exp (z - 1)‖ := hpow
    _ ≤ n * (2 * ‖z - 1‖ ^ 2) := by gcongr
    _ = 2 * n * ‖z - 1‖ ^ 2 := by ring

end Complex
