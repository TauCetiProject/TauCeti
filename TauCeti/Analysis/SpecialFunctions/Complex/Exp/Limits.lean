/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of the complex exponential

As `Re ζ → +∞`, `exp ζ` tends to infinity (Mathlib's `Complex.tendsto_exp_comap_re_atTop`), so
`exp (-ζ)` tends to `0`. In the logarithmic coordinate `z = exp ζ` this is `z⁻¹ → 0` as
`z → ∞`.

For small arguments, the quadratic remainder `exp P - 1 - P` is `O(‖P‖²)`. Hence if
`‖P y‖ ≤ C / y` as `y → +∞`, the scaled remainder `y (exp (P y) - 1 - P y)` tends to `0`.

## Main results

* `Complex.tendsto_exp_neg_comap_re_atTop`: `exp (-ζ) → 0` as `Re ζ → +∞`.
* `Complex.tendsto_ofReal_mul_exp_sub_one_sub_self_of_norm_le_div`:
  `y (exp (P y) - 1 - P y) → 0` as `y → +∞` when `‖P y‖ ≤ C / y` eventually.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- If `P y` is bounded in norm by `C / y` at positive infinity, then the scaled exponential
remainder `y * (exp (P y) - 1 - P y)` tends to zero. -/
theorem tendsto_ofReal_mul_exp_sub_one_sub_self_of_norm_le_div {P : ℝ → ℂ} {C : ℝ}
    (hP : ∀ᶠ y in atTop, ‖P y‖ ≤ C / y) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * (exp (P y) - 1 - P y)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun y : ℝ ↦ C ^ 2 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop C, hP] with y hy hyC hPy
  have h₁ : ‖P y‖ ≤ 1 := hPy.trans ((div_le_one hy).2 hyC)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hy.le]
  calc
    _ ≤ y * ‖P y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le h₁) hy.le
    _ ≤ y * (C / y) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPy 2) hy.le
    _ = _ := by field_simp

/-- `exp (-ζ)` tends to `0` as `Re ζ → +∞`. -/
theorem tendsto_exp_neg_comap_re_atTop :
    Tendsto (fun ζ ↦ exp (-ζ)) (comap re atTop) (𝓝 0) := by
  simpa only [Function.comp_def, exp_neg] using
    tendsto_inv₀_cobounded.comp tendsto_exp_comap_re_atTop

end Complex
