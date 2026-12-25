/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Scale-`r` Poisson-type kernel bounds

Let `E` be a finite-dimensional real normed space with an additive Haar measure `mu`.  This file
proves integrability and integral bounds, uniform in `r` and `x`, for the scale-`r` Poisson-type
kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`, `0 < δ`, `0 ≤ r`: the row and column estimates in
Schur's test for operators whose kernels are dominated by it, as in the `T(1)` theorem.

## Main declarations

* `TauCeti.integral_one_add_norm_rpow_neg_le`: the explicit bound at `r = 1`, `x = 0`.
* `TauCeti.integrable_rpow_div_add_norm_sub_rpow`, `TauCeti.integral_rpow_div_add_norm_sub_rpow_le`,
  and `TauCeti.lintegral_rpow_div_add_norm_sub_rpow_le`: integrability, and the uniform bound
  `mu.real (ball 0 1) * (1 + dim E / δ)` for the integral and the lower integral.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Explicit bound for the integral of a shifted norm power: for `0 < δ` and any additive Haar
measure `mu`, `∫ (1 + ‖y‖) ^ (-(dim E + δ)) ∂mu ≤ mu.real (ball 0 1) * (1 + dim E / δ)`. -/
theorem integral_one_add_norm_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : E, (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ) := by
  have hint := integrable_one_add_norm (μ := mu) (r := (Module.finrank ℝ E : ℝ) + δ) (by linarith)
  have hout : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + δ)))
      (closedBall 0 1)ᶜ mu := by
    simpa using integrableOn_norm_sub_rpow_compl_closedBall (mu := mu)
      (s := -((Module.finrank ℝ E : ℝ) + δ)) (by linarith) one_pos (0 : E)
  have hball : ∫ y in closedBall (0 : E) 1, (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      mu.real (ball (0 : E) 1) := by
    refine (setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun y _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (norm_nonneg y))
        (neg_nonpos.2 (by positivity))).trans_eq ?_
    simp [mu.addHaar_real_closedBall (0 : E) zero_le_one]
  have hcompl : ∫ y in (closedBall (0 : E) 1)ᶜ,
      (1 + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
        mu.real (ball (0 : E) 1) * ((Module.finrank ℝ E : ℝ) / δ) := by
    refine (setIntegral_mono_on hint.integrableOn hout measurableSet_closedBall.compl
      fun y hy ↦ Real.rpow_le_rpow_of_nonpos (one_pos.trans (by simpa using hy))
        (le_add_of_nonneg_left zero_le_one) (neg_nonpos.2 (by positivity))).trans_eq ?_
    rw [integral_norm_rpow_compl_closedBall (by linarith) zero_le_one, Real.one_rpow]
    ring
  rw [← integral_add_compl measurableSet_closedBall hint, mul_one_add]
  exact add_le_add hball hcompl

/-- The scale-`r` Poisson-type kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` is integrable
with respect to any additive Haar measure `mu` for `0 < δ` and `0 ≤ r`. -/
theorem integrable_rpow_div_add_norm_sub_rpow {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    Integrable (fun y : E ↦ r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) mu := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Real.zero_rpow hδ.ne']
  refine (((integrable_add_norm_rpow_neg mu (q := (Module.finrank ℝ E : ℝ) + δ) (by linarith)
    hr).comp_sub_left x).const_mul (r ^ δ)).congr (ae_of_all _ fun y ↦ ?_)
  beta_reduce
  rw [Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- Uniform Haar-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its integral over `E` is at most
`mu.real (ball 0 1) * (1 + dim E / δ)`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem integral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫ y : E, r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) ∂mu ≤
      mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Real.zero_rpow hδ.ne', zero_div, integral_zero]; positivity
  have hker (y : E) : r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) =
      r ^ δ * (r + ‖x - y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ)) := by
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hexp : δ + ((Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + δ)) = 0 := by ring
  simp_rw [hker]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun y : E ↦ (r + ‖y‖) ^ (-((Module.finrank ℝ E : ℝ) + δ))) mu x,
    integral_add_norm_rpow_neg mu _ hr, ← mul_assoc, ← Real.rpow_add hr, hexp,
    Real.rpow_zero, one_mul]
  exact integral_one_add_norm_rpow_neg_le hδ

/-- Uniform lower-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its lower integral over `E` is at most
`ENNReal.ofReal (mu.real (ball 0 1) * (1 + dim E / δ))`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem lintegral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpow_div_add_norm_sub_rpow hδ hr x)
    (ae_of_all _ fun y ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_rpow_div_add_norm_sub_rpow_le hδ hr x)

end TauCeti
