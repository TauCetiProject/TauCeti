/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Raabe's formula

The integral of `log Γ` over an interval of unit length:
`∫_a^{a+1} log Γ(x) dx = a log a − a + (1/2) log(2π)` for `a ≥ 0`.

For `a = 0`, Euler's reflection formula reduces the integral to that of `log sin` over `[0, π]`.
The general case follows from `log Γ(x + 1) − log Γ(x) = log x`.

## Main results

* `Real.intervalIntegrable_log_Gamma`: `log Γ` is integrable on bounded intervals in `[0, ∞)`.
* `Real.integral_log_Gamma_zero_one`: `∫_0^1 log Γ(x) dx = (1/2) log(2π)`.
* `Real.integral_log_Gamma_add_one`: Raabe's formula.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Real

private theorem log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log x + log (Gamma x) := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']

private theorem intervalIntegrable_log_Gamma_add_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x ↦ log (Gamma (x + 1))) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have hx : 0 < x + 1 := by linarith [(le_inf ha hb).trans hx.1]
  exact ContinuousAt.comp (f := (· + 1)) (g := log ∘ Gamma)
    (differentiableAt_log_Gamma (ne_neg_natCast_of_pos hx)).continuousAt (by fun_prop)

/-- `log Γ` is integrable on every bounded interval contained in `[0, ∞)`. -/
theorem intervalIntegrable_log_Gamma {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x ↦ log (Gamma x)) volume a b := by
  refine ((intervalIntegrable_log_Gamma_add_one ha hb).sub
    intervalIntegral.intervalIntegrable_log').congr fun x hx ↦ ?_
  have hx : 0 < x := (le_inf ha hb).trans_lt hx.1
  rw [log_Gamma_add_one hx, add_sub_cancel_left]

/-- `∫_0^1 log Γ(x) dx = (1/2) log(2π)`. -/
theorem integral_log_Gamma_zero_one : ∫ x in (0 : ℝ)..1, log (Gamma x) = log (2 * π) / 2 := by
  have hint := intervalIntegrable_log_Gamma le_rfl zero_le_one
  have hreflect : ∫ x in (0 : ℝ)..1, log (Gamma (1 - x)) = ∫ x in (0 : ℝ)..1, log (Gamma x) := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun x ↦ log (Gamma x)) 1
  have hint' : IntervalIntegrable (fun x ↦ log (Gamma (1 - x))) volume 0 1 := by
    simpa using (hint.comp_sub_left 1).symm
  have hsin : ∫ x in (0 : ℝ)..1, log (sin (π * x)) = -log 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ log (sin x)) pi_ne_zero, mul_zero,
      mul_one, integral_log_sin_zero_pi, smul_eq_mul]
    field_simp
  have hsinint : IntervalIntegrable (fun x ↦ log (sin (π * x))) volume 0 1 := by
    have h := (intervalIntegrable_log_sin (a := 0) (b := π)).comp_mul_left (c := π)
    simpa [pi_ne_zero, Function.comp_def] using h
  -- Euler's reflection formula, away from the endpoints.
  have hsum : ∫ x in (0 : ℝ)..1, (log (Gamma x) + log (Gamma (1 - x))) =
      ∫ x in (0 : ℝ)..1, (log π - log (sin (π * x))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ x : ℝ, x ≠ 1 := Measure.ae_ne volume 1
    filter_upwards [h1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hs : 0 < sin (π * x) :=
      sin_pos_of_pos_of_lt_pi (by have := hx.1; positivity) (by nlinarith [pi_pos])
    rw [← log_mul (Gamma_pos_of_pos hx.1).ne' (Gamma_pos_of_pos (sub_pos.2 hx1)).ne',
      Gamma_mul_Gamma_one_sub, log_div pi_ne_zero hs.ne']
  rw [intervalIntegral.integral_add hint hint', hreflect,
    intervalIntegral.integral_sub intervalIntegrable_const hsinint, hsin] at hsum
  rw [log_mul two_ne_zero pi_ne_zero]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hsum
  linarith

/-- **Raabe's formula**: `∫_a^{a+1} log Γ(x) dx = a log a − a + (1/2) log(2π)` for `a ≥ 0`. -/
theorem integral_log_Gamma_add_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in a..a + 1, log (Gamma x) = a * log a - a + log (2 * π) / 2 := by
  have h1 := zero_le_one (α := ℝ)
  have ha1 : 0 ≤ a + 1 := by positivity
  have hshift : ∫ x in (1 : ℝ)..a + 1, log (Gamma x) = ∫ x in (0 : ℝ)..a, log (Gamma (x + 1)) := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ log (Gamma x)), zero_add]
  have hstep : (∫ x in (0 : ℝ)..a, log (Gamma (x + 1))) - ∫ x in (0 : ℝ)..a, log (Gamma x) =
      a * log a - a := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_log_Gamma_add_one le_rfl ha)
      (intervalIntegrable_log_Gamma le_rfl ha)]
    have hlog : ∫ x in (0 : ℝ)..a, log x = a * log a - a := by simp [integral_log]
    rw [← hlog]
    refine intervalIntegral.integral_congr_ae (.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le ha] at hx
    rw [log_Gamma_add_one hx.1, add_sub_cancel_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_Gamma le_rfl ha) (intervalIntegrable_log_Gamma ha ha1)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_Gamma le_rfl h1) (intervalIntegrable_log_Gamma h1 ha1)
  linarith [integral_log_Gamma_zero_one]

end Real
