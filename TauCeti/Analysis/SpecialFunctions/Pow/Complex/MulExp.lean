/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rescaling by a principal power times an exponential

Large-argument expansions are stated for a function normalized by a factor `z ^ r * exp z`, with
`r` real. For `z ≠ 0` this factor has norm `‖z‖ ^ r * exp (re z)`, so a bound for the normalized
function is the same as a bound for the function itself.

## Main results

* `Complex.norm_eq_exp_neg_re_mul_rpow_neg_mul_norm`: the norm of `u` in terms of the norm of
  `z ^ r * exp z * u`.
-/

public section

namespace Complex

/-- For `z ≠ 0` and a real exponent `r`, the norm of `u` in terms of the norm of
`z ^ r * exp z * u`. -/
theorem norm_eq_exp_neg_re_mul_rpow_neg_mul_norm {z : ℂ} (hz : z ≠ 0) (r : ℝ) (u : ℂ) :
    ‖u‖ = Real.exp (-z.re) * ‖z‖ ^ (-r) * ‖z ^ (r : ℂ) * exp z * u‖ := by
  have hr : ‖z‖ ^ r ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) r).ne'
  rw [norm_mul, norm_mul, norm_cpow_real, norm_exp, Real.rpow_neg (norm_nonneg z), Real.exp_neg]
  field_simp

end Complex
