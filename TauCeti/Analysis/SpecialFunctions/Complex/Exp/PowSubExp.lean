/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Product

/-!
# Comparing `z ^ n` with `exp (n (z - 1))`

For `z` in the closed unit disc, `z ^ n` differs from `exp (n (z - 1))` by at most
`n ‖z - 1‖ ^ 2 / 2`. When `z` is the value at a point of the characteristic function of a law `μ`,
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
`n ‖z - 1‖ ^ 2 / 2`. -/
theorem norm_pow_sub_exp_natCast_mul_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - exp (n * (z - 1))‖ ≤ n * ‖z - 1‖ ^ 2 / 2 := by
  simpa [exp_eq_exp_ℂ, mul_div_assoc, mul_sub] using
    TauCeti.norm_prod_one_add_sub_exp_sum_le (Finset.range n) (z := fun _ ↦ z - 1)
      (by simpa using fun _ _ ↦ hz)

end Complex
