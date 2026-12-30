/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.JensenShannon.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Smul

/-!
# The Jensen–Shannon divergence as an integral

Let `ξ = α μ + (1 - α) ν` be the mixture of two finite measures with weight `α ∈ [0, 1]`, and let
`u` and `v` be the Radon–Nikodym derivatives of `μ` and `ν` with respect to `ξ`. Then
`α u + (1 - α) v = 1` almost everywhere, and
`JS_α(μ, ν) = ∫ (α u log u + (1 - α) v log v) dξ`.

For `0 < α < 1` both measures are absolutely continuous with respect to `ξ`, so `u` and `v` are
their densities. For `α = 0` or `α = 1` this can fail for the measure of weight `0`: then its
derivative is only the density of its absolutely continuous part, and it does not contribute to the
integral.

## Main results

* `TauCeti.jensenShannon_eq_lintegral`: the integral formula.
* `TauCeti.ae_nonneg_jensenShannon_integrand`: the integrand is nonnegative almost everywhere.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {α : ℝ≥0}

/-- The integrand `α u log u + (1 - α) v log v` of `jensenShannon_eq_lintegral` is nonnegative
almost everywhere: `x ↦ x log x` is convex and vanishes at `α u + (1 - α) v = 1`. -/
theorem ae_nonneg_jensenShannon_integrand (hα : α ≤ 1) (μ ν : Measure X) [SigmaFinite μ]
    [SigmaFinite ν] :
    ∀ᵐ x ∂(α • μ + (1 - α) • ν),
      0 ≤ α * ((μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal) +
        (1 - α) * ((ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal) := by
  have hsum := Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one μ ν α (1 - α)
  rw [NNReal.coe_sub hα, NNReal.coe_one] at hsum
  filter_upwards [hsum] with x hx
  have h := convexOn_mul_log.2
    (mem_Ici.2 (ENNReal.toReal_nonneg (a := μ.rnDeriv (α • μ + (1 - α) • ν) x)))
    (mem_Ici.2 (ENNReal.toReal_nonneg (a := ν.rnDeriv (α • μ + (1 - α) • ν) x)))
    α.coe_nonneg (sub_nonneg.2 (by exact_mod_cast hα)) (add_sub_cancel (α : ℝ) 1)
  simpa only [smul_eq_mul, hx, log_one, mul_zero] using h

/-- The Jensen–Shannon divergence as an integral over the mixture `ξ = α μ + (1 - α) ν`: with `u`
and `v` the Radon–Nikodym derivatives of `μ` and `ν` with respect to `ξ`, it is
`∫ (α u log u + (1 - α) v log v) dξ`. The integrand is nonnegative almost everywhere, by
`ae_nonneg_jensenShannon_integrand`. At the weights `0` and `1`, one of the measures may have a
singular part with respect to `ξ`, but its term has coefficient `0`. -/
theorem jensenShannon_eq_lintegral (hα : α ≤ 1) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    jensenShannon α μ ν = ∫⁻ x, ENNReal.ofReal
      (α * ((μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (μ.rnDeriv (α • μ + (1 - α) • ν) x).toReal) +
        (1 - α) * ((ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal *
          log (ν.rnDeriv (α • μ + (1 - α) • ν) x).toReal)) ∂(α • μ + (1 - α) • ν) := by
  -- For `0 < α < 1` both measures are dominated by the mixture; otherwise one weight is `0`.
  rw [jensenShannon_def, mul_klDiv_add_mul_klDiv_eq_lintegral_klFun
    (fun h ↦ Measure.absolutelyContinuous_smul_add_smul_left h (1 - α) μ ν)
    (fun h ↦ Measure.absolutelyContinuous_smul_add_smul_right α h μ ν)]
  refine lintegral_congr_ae ?_
  have hsum := Measure.mul_toReal_rnDeriv_add_mul_toReal_rnDeriv_eq_one μ ν α (1 - α)
  rw [NNReal.coe_sub hα, NNReal.coe_one] at hsum
  filter_upwards [hsum] with x hx
  rw [NNReal.coe_sub hα, NNReal.coe_one, klFun_apply, klFun_apply]
  congr 1
  linear_combination -hx

end TauCeti
