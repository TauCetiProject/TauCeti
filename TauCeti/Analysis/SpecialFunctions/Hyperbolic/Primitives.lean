/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Primitives of the hyperbolic secant and cosecant

The Gudermannian `2 arctan (exp x)` is a primitive of the hyperbolic secant `(cosh x)⁻¹`
(`Real.hasDerivAt_two_mul_arctan_exp`) and tends to `π` at `+∞`
(`Real.tendsto_two_mul_arctan_exp_atTop`). Away from `0`, `log (tanh (x / 2))` is a primitive of the
hyperbolic cosecant `(sinh x)⁻¹` (`Real.hasDerivAt_log_tanh_half`) and tends to `0` at `+∞`
(`Real.tendsto_log_tanh_half_atTop`). These evaluate the half-line integrals of `(cosh x)⁻¹` and
`(sinh x)⁻¹` in `TauCeti/MeasureTheory/Integral/Cosh.lean` and
`TauCeti/MeasureTheory/Integral/Sinh.lean`.
-/

public section

open Filter
open scoped Topology

namespace Real

/-- The Gudermannian `2 arctan (exp x)` is a primitive of the hyperbolic secant. -/
theorem hasDerivAt_two_mul_arctan_exp (x : ℝ) :
    HasDerivAt (fun x ↦ 2 * arctan (exp x)) (cosh x)⁻¹ x := by
  refine (((hasDerivAt_arctan _).comp x (hasDerivAt_exp x)).const_mul 2).congr_deriv ?_
  rw [cosh_eq, exp_neg]
  field_simp
  ring

/-- The Gudermannian `2 arctan (exp x)` tends to `π` at `+∞`. -/
theorem tendsto_two_mul_arctan_exp_atTop :
    Tendsto (fun x ↦ 2 * arctan (exp x)) atTop (𝓝 π) := by
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_exp_atTop
  simpa [Function.comp_def, mul_div_cancel₀] using h.const_mul 2

/-- `log (tanh (x / 2))` is a primitive of the hyperbolic cosecant away from `0`. For `x < 0`
this uses that `Real.log` is even. -/
theorem hasDerivAt_log_tanh_half {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x ↦ log (tanh (x / 2))) (sinh x)⁻¹ x := by
  have hs : sinh (x / 2) ≠ 0 := sinh_ne_zero.2 (div_ne_zero hx two_ne_zero)
  have ht : tanh (x / 2) ≠ 0 := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_ne_zero hs (cosh_pos _).ne'
  refine (((hasDerivAt_tanh _).comp x ((hasDerivAt_id x).div_const 2)).log ht).congr_deriv ?_
  have := (cosh_pos (x / 2)).ne'
  conv_rhs => rw [← mul_div_cancel₀ x (two_ne_zero' ℝ), sinh_two_mul]
  simp only [Function.comp_apply, id_eq, tanh_eq_sinh_div_cosh]
  field_simp

/-- `log (tanh (x / 2))` tends to `0` at `+∞`. -/
theorem tendsto_log_tanh_half_atTop :
    Tendsto (fun x ↦ log (tanh (x / 2))) atTop (𝓝 0) := by
  have h := ((continuousAt_log one_ne_zero).tendsto.comp tendsto_tanh_atTop).comp
    (tendsto_id.atTop_div_const two_pos)
  simpa [Function.comp_def] using h

end Real
