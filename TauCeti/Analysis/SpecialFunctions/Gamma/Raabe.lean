/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Raabe's formula

The integral of `log Γ` over an interval of unit length:
`∫_a^{a+1} log Γ(x) dx = a log a − a + (1/2) log(2π)` for every real `a`, where
`Real.log x = log |x|`. For `a > 0` the corresponding integral of the digamma function is `log a`.

For `a = 0`, Euler's reflection formula reduces the integral to that of `log sin` over `[0, π]`.
The general case follows from `log Γ(x + 1) − log Γ(x) = log x`, which holds off the poles of `Γ`.

## Main results

* `Real.intervalIntegrable_log_Gamma`: `log Γ` is integrable on bounded intervals.
* `Real.integral_log_Gamma_zero_one`: `∫_0^1 log Γ(x) dx = (1/2) log(2π)`.
* `Real.integral_log_Gamma_add_one`: Raabe's formula.
* `Real.integral_digamma_add_one`: `∫_a^{a+1} ψ(x) dx = log a` for `a > 0`.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Real

/-- `log Γ` is integrable on every bounded interval, including across the poles of `Γ`. -/
theorem intervalIntegrable_log_Gamma (a b : ℝ) :
    IntervalIntegrable (fun x ↦ log (Gamma x)) volume a b := by
  -- `1 / Γ` is real analytic, being the restriction of an entire function.
  have h : AnalyticOnNhd ℝ (fun x : ℝ ↦ (Gamma x)⁻¹) univ := fun x _ ↦ by
    have hx := (Complex.differentiable_one_div_Gamma.analyticAt (x : ℂ)).re_ofReal
    simpa only [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re] using hx
  have hlog := (h.mono (subset_univ (uIcc a b))).meromorphicOn.intervalIntegrable_log.neg
  simpa only [Function.comp_def, Pi.neg_def, log_inv, neg_neg] using hlog

/-- The logarithmic recurrence of `Γ` holds at almost every real point. -/
private theorem ae_log_Gamma_add_one :
    ∀ᵐ x : ℝ, log (Gamma (x + 1)) = log x + log (Gamma x) := by
  filter_upwards [(countable_range fun m : ℕ ↦ -(m : ℝ)).ae_notMem volume] with x hx
  exact log_Gamma_add_one fun m hm ↦ hx ⟨m, hm.symm⟩

/-- `∫_0^1 log Γ(x) dx = (1/2) log(2π)`. -/
theorem integral_log_Gamma_zero_one : ∫ x in (0 : ℝ)..1, log (Gamma x) = log (2 * π) / 2 := by
  have hint := intervalIntegrable_log_Gamma 0 1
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

/-- **Raabe's formula**: `∫_a^{a+1} log Γ(x) dx = a log a − a + (1/2) log(2π)` for every real `a`.
Here `Real.log x = log |x|`, so for negative arguments `log Γ(x)` and `log a` are `log |Γ(x)|` and
`log |a|`. -/
theorem integral_log_Gamma_add_one (a : ℝ) :
    ∫ x in a..a + 1, log (Gamma x) = a * log a - a + log (2 * π) / 2 := by
  have hint := intervalIntegrable_log_Gamma
  have hshift : ∫ x in (1 : ℝ)..a + 1, log (Gamma x) = ∫ x in (0 : ℝ)..a, log (Gamma (x + 1)) := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ log (Gamma x)), zero_add]
  have hstep : ∫ x in (0 : ℝ)..a, log (Gamma (x + 1)) =
      a * log a - a + ∫ x in (0 : ℝ)..a, log (Gamma x) := by
    have hlog : ∫ x in (0 : ℝ)..a, log x = a * log a - a := by simp [integral_log]
    rw [← hlog, ← intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log' (hint 0 a)]
    exact intervalIntegral.integral_congr_ae (ae_log_Gamma_add_one.mono fun x hx _ ↦ hx)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a (a + 1))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 (a + 1))
  linarith [integral_log_Gamma_zero_one]

/-- The digamma counterpart of Raabe's formula: `∫_a^{a+1} ψ(x) dx = log a` for `a > 0`. For
`a ≤ 0` the interval `[a, a + 1]` contains a pole of `ψ`. -/
theorem integral_digamma_add_one {a : ℝ} (ha : 0 < a) :
    ∫ x in a..a + 1, digamma x = log a := by
  have hsub : uIcc a (a + 1) ⊆ Ioi 0 :=
    ordConnected_Ioi.uIcc_subset (mem_Ioi.2 ha) (mem_Ioi.2 (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_log_Gamma (ne_neg_natCast_of_pos (hsub hx)))
    (TauCeti.contDiffOn_digamma_Ioi.continuousOn.mono hsub).intervalIntegrable]
  simp only [Function.comp_apply]
  rw [log_Gamma_add_one (ne_neg_natCast_of_pos ha), add_sub_cancel_right]

end Real
