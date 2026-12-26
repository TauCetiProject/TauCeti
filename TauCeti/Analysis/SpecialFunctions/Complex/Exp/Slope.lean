/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The difference quotient of a complex exponential at `0`

For `c : ℂ`, the function `t ↦ exp (c t)` of a real variable has derivative `c` at `0`. This file
records that derivative in the difference-quotient form

`t⁻¹ • (exp (c t) - 1) → c` as `t → 0`, `t ≠ 0`.

In particular the difference quotient is integrable on every bounded interval, including across
`0`; this is Dini's condition at `0` for `t ↦ exp (c t)`.

Restricting to `t → 0⁺` (via `nhdsGT_le_nhdsNE`) gives the shape a generator difference quotient
takes: the semigroup parameter of a C₀-semigroup runs over the nonnegative reals, so its
generator is a limit along `𝓝[>] 0`.

For a purely imaginary `c = i a`, with `a` real, the difference quotients are moreover bounded by
`|a|` for every `t`, since `t ↦ exp (i a t)` moves along the unit circle at speed `|a|`. This
uniform bound is the domination that turns the pointwise limit into a dominated-convergence
statement, for instance for the generator of a unitary group `exp (i t A)`.

## Main results

* `TauCeti.tendsto_inv_smul_exp_mul_ofReal_sub_one`: the difference quotient of
  `t ↦ exp (c t)` at `0` tends to `c`.
* `TauCeti.intervalIntegrable_inv_smul_exp_mul_ofReal_sub_one`: the difference quotient of
  `t ↦ exp (c t)` at `0` is integrable on every bounded interval.
* `TauCeti.norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_le`: the difference quotients of
  `t ↦ exp (i a t)` at `0` are bounded by `|a|`.
* `TauCeti.norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_sub_I_mul_ofReal_le`: they differ
  from their limit `i a` by at most `2 |a|`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- The difference quotient of `t ↦ exp (c t)` at `0`, taken along the punctured real line,
tends to `c`: the derivative of a complex exponential at the origin. -/
theorem tendsto_inv_smul_exp_mul_ofReal_sub_one (c : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp (c * t) - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c).cexp.tendsto_slope_zero

/-- **Dini's condition for a complex exponential**: the difference quotient of `t ↦ exp (c t)` at
`0` is integrable on every bounded interval, including across `0`. -/
theorem intervalIntegrable_inv_smul_exp_mul_ofReal_sub_one (c : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t⁻¹ • (Complex.exp (c * t) - 1)) volume a b := by
  have hcont : Continuous (dslope (fun t : ℝ => Complex.exp (c * t)) 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨by fun_prop, ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c).cexp.differentiableAt⟩
  refine (hcont.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
  simp [dslope_of_ne _ ht, slope_def_module]

/-- For real `a`, the difference quotients `t⁻¹ (exp (i a t) - 1)` of `t ↦ exp (i a t)` at `0`
are bounded by `|a|`, uniformly in `t`. -/
theorem norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_le (a t : ℝ) :
    ‖t⁻¹ • (Complex.exp (Complex.I * a * t) - 1)‖ ≤ |a| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  calc ‖t⁻¹ • (Complex.exp (Complex.I * a * t) - 1)‖
      = |t|⁻¹ * ‖Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) - 1‖ := by
        simp [mul_assoc]
    _ ≤ |t|⁻¹ * ‖a * t‖ := by
        gcongr
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |a| := by
        rw [Real.norm_eq_abs, abs_mul]
        field_simp

/-- For real `a`, the difference quotients `t⁻¹ (exp (i a t) - 1)` of `t ↦ exp (i a t)` at `0`
differ from their limit `i a` by at most `2 |a|`, uniformly in `t`. -/
theorem norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_sub_I_mul_ofReal_le (a t : ℝ) :
    ‖t⁻¹ • (Complex.exp (Complex.I * a * t) - 1) - Complex.I * a‖ ≤ 2 * |a| :=
  calc _ ≤ ‖t⁻¹ • (Complex.exp (Complex.I * a * t) - 1)‖ + ‖Complex.I * a‖ := norm_sub_le _ _
    _ ≤ |a| + |a| := by
        gcongr
        · exact norm_inv_smul_exp_I_mul_ofReal_mul_ofReal_sub_one_le a t
        · simp
    _ = 2 * |a| := (two_mul _).symm

end TauCeti

end
