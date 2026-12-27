/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The function `log |1 - exp (-t)|`

The function `g(t) = log |1 - exp (-t)|` is smooth away from its logarithmic singularity at `t = 0`.
It is the derivative of the real part of the dilogarithm `Li₂(exp (-t))`, and its values at the
multiples of `ε` are the logarithms of the factors of a finite Euler product at `q = exp (-ε)`. As
`log x = log |x|` for real `x`, the statements are about `log (1 - exp (-t))`.

## Main results

* `Real.hasDerivAt_log_one_sub_exp_neg`: `g'(t) = exp (-t) / (1 - exp (-t))` for `t ≠ 0`.
* `Real.hasDerivAt_exp_neg_div_one_sub_exp_neg`: `g''(t) = -exp (-t) / (1 - exp (-t)) ^ 2` for
  `t ≠ 0`.
* `Real.contDiffAt_log_one_sub_exp_neg`: `g` is smooth at every `t ≠ 0`.
* `Real.isBigO_log_one_sub_exp_neg_add_sub`: the first-order expansion of `g` at `s ≠ 0`.
-/

public section

open Asymptotics
open scoped Topology

namespace Real

/-- For `t ≠ 0` the derivative of `t ↦ log |1 - exp (-t)|` is `exp (-t) / (1 - exp (-t))`. -/
theorem hasDerivAt_log_one_sub_exp_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ log (1 - exp (-t))) (exp (-t) / (1 - exp (-t))) t := by
  simpa using ((hasDerivAt_neg t).exp.const_sub 1).log (one_sub_exp_neg_ne_zero ht)

/-- For `t ≠ 0` the derivative of `t ↦ exp (-t) / (1 - exp (-t))` is
`-exp (-t) / (1 - exp (-t)) ^ 2`. This is the second derivative of `t ↦ log |1 - exp (-t)|`. -/
theorem hasDerivAt_exp_neg_div_one_sub_exp_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t ↦ exp (-t) / (1 - exp (-t))) (-exp (-t) / (1 - exp (-t)) ^ 2) t := by
  have hexp := (hasDerivAt_neg t).exp
  refine (hexp.fun_div (hexp.const_sub 1) (one_sub_exp_neg_ne_zero ht)).congr_deriv ?_
  ring

/-- The function `t ↦ log |1 - exp (-t)|` is smooth at every `t ≠ 0`. -/
theorem contDiffAt_log_one_sub_exp_neg {n : WithTop ℕ∞} {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ n (fun t ↦ log (1 - exp (-t))) t :=
  ContDiffAt.log (by fun_prop) (one_sub_exp_neg_ne_zero ht)

/-- **The first-order expansion of `g(t) = log |1 - exp (-t)|` at `s ≠ 0`**:
`g(s + y) = g(s) + exp (-s) / (1 - exp (-s)) y + O(y ^ 2)`. -/
theorem isBigO_log_one_sub_exp_neg_add_sub {s : ℝ} (hs : s ≠ 0) :
    (fun y ↦ log (1 - exp (-(s + y))) - log (1 - exp (-s)) - exp (-s) / (1 - exp (-s)) * y)
      =O[𝓝 0] fun y ↦ y ^ 2 := by
  refine ((contDiffAt_log_one_sub_exp_neg (n := (2 : ℕ)) hs).isBigO_sub_sum_iteratedDeriv
    |>.comp_tendsto (map_add_left_nhds_zero s).le).congr (fun y ↦ ?_) fun y ↦ by simp
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, (hasDerivAt_log_one_sub_exp_neg hs).deriv, add_sub_cancel_left, smul_eq_mul]
  simp
  ring

end Real
