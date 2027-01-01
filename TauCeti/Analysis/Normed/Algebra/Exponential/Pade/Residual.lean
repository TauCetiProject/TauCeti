/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Error
import TauCeti.Analysis.Analytic.ComplexPower
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Evaluating the Padé residual at the boundary of absolute convergence

Write `P, Q` for the numerator and denominator of the diagonal Padé approximant of the
exponential. If the series of `R(z) = exp(-z) P(z) / Q(z) - 1` converges absolutely at a
Banach algebra element `x`, then `Q(x) R(x) = exp(-x) P(x) - Q(x)`. Here `R(x)` denotes
the **sum** of the series. Multiplying through before evaluation avoids assuming that
`Q(x)` is a unit or that the series converges on a larger ball.

At a scalar zero of `Q` this identity would force `P` to vanish too. We rule out common
zeros by cancelling the linear factor in the formal order condition and using uniqueness.
Thus convergence of the scalar majorant at a radius excludes all poles on the closed disk.
-/

public section

open Polynomial NormedSpace
open scoped ENNReal NNReal

namespace TauCeti

private noncomputable def residualSeries (m : ℕ) : PowerSeries ℂ :=
  taylorSeries
    (fun z ↦ Complex.exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0

private theorem coeff_residualSeries (m n : ℕ) :
    PowerSeries.coeff n (residualSeries m) = padeResidualCoeff m n := by
  rw [residualSeries, padeResidualCoeff_def]
  exact AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div
    (analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one m) n

private theorem mul_residualSeries (m : ℕ) :
    (padeDen m m : PowerSeries ℂ) * residualSeries m =
      PowerSeries.rescale (-1) (PowerSeries.exp ℂ) * (padeNum m m : PowerSeries ℂ) -
        (padeDen m m : PowerSeries ℂ) := by
  have ha (p : ℂ[X]) : AnalyticAt ℂ (fun z ↦ p.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial _ 0 trivial
  have he : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-1 * z)) 0 := by fun_prop
  rw [← Polynomial.taylorSeries_eval_zero, residualSeries,
    ← taylorSeries_mul (ha _) (analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one m),
    ← taylorSeries_cexp_const_mul_zero, ← Polynomial.taylorSeries_eval_zero,
    ← taylorSeries_mul he (ha _), ← taylorSeries_sub (he.mul (ha _)) (ha _)]
  apply taylorSeries_congr
  filter_upwards [(ha (padeDen m m)).continuousAt.eventually_ne (y := 0) (by simp)] with z hz
  simp only [Pi.mul_apply, Pi.sub_apply, neg_one_mul]
  field_simp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

variable [CompleteSpace 𝔸]

/-- Evaluation after clearing the Padé denominator. The norm convergence hypothesis
is on the terms at `x` itself; no assumption on the spectrum of `x` is needed. -/
theorem aeval_padeDen_mul_tsum_padeResidualCoeff {m : ℕ} {x : 𝔸}
    (h : Summable fun i ↦ ‖padeResidualCoeff m i • x ^ i‖) :
    aeval x (padeDen m m) * (∑' i, padeResidualCoeff m i • x ^ i) =
      exp (-x) * aeval x (padeNum m m) - aeval x (padeDen m m) := by
  simp_rw [← coeff_residualSeries] at h ⊢
  have hp := PowerSeries.summable_norm_coeff_coe_smul_pow (padeNum m m) x
  have hq := PowerSeries.summable_norm_coeff_coe_smul_pow (padeDen m m) x
  have he := PowerSeries.summable_norm_coeff_rescale_exp_smul_pow (-1 : ℂ) x
  have hn : Summable fun i ↦ ‖PowerSeries.coeff i (-(padeDen m m : PowerSeries ℂ)) • x ^ i‖ := by
    simpa only [map_neg, neg_smul, norm_neg] using hq
  rw [← PowerSeries.evalAt_def (residualSeries m), ← PowerSeries.evalAt_coe (padeDen m m),
    ← PowerSeries.evalAt_mul_of_summable_norm hq h, mul_residualSeries, sub_eq_add_neg,
    PowerSeries.evalAt_add_of_summable_norm (PowerSeries.summable_norm_coeff_mul_smul_pow he hp) hn,
    PowerSeries.evalAt_mul_of_summable_norm he hp]
  simp only [PowerSeries.evalAt_neg, PowerSeries.evalAt_coe, PowerSeries.evalAt_rescale,
    PowerSeries.evalAt_exp, neg_one_smul, sub_eq_add_neg]

/-- A finite majorant at `r` rules out poles even on the boundary of the disk. -/
theorem lt_padeRadius_of_summable {m : ℕ} {r : ℝ≥0}
    (h : Summable fun i ↦ ‖padeResidualCoeff m i‖ * (r : ℝ) ^ i) :
    (r : ℝ≥0∞) < padeRadius m := by
  apply lt_padeRadius_iff.mpr
  intro z hz
  by_contra! he
  have hle : ‖z‖ ≤ (r : ℝ) := he
  have hs : Summable fun i ↦ ‖padeResidualCoeff m i • z ^ i‖ := by
    simp_rw [← coeff_residualSeries] at h ⊢
    exact PowerSeries.summable_norm_smul_pow_of_norm_le h hle
  have hq := aeval_padeDen_mul_tsum_padeResidualCoeff hs
  rw [coe_aeval_eq_eval, hz, zero_mul, sub_zero,
    ← Complex.exp_eq_exp_ℂ] at hq
  exact (mul_ne_zero (Complex.exp_ne_zero _) (eval_padeNum_ne_zero_of_eval_padeDen_eq_zero hz))
    hq.symm

end TauCeti
