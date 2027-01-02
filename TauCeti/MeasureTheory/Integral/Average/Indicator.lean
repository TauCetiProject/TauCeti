/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Averages and indicators

The average over a set `t` of the norm of the indicator of a measurable set `s`, with value `1`,
is the proportion `μ (s ∩ t) / μ t` of `t` that `s` covers. No assumption is made on `t`: when
`μ t` is `0` or `∞` both sides follow the conventions of `ENNReal` division.

Conversely, averaging over a measurable set `V` of finite measure is integrating against the
indicator of `V` normalized by `μ V`, as an `Lᵖ` class. The average is written as the integral
against the conditional measure `ProbabilityTheory.cond μ V`.

## Main results

* `TauCeti.setLAverage_enorm_indicator_one`: `⨍⁻_t ‖1_s‖ₑ ∂μ = μ (s ∩ t) / μ t`.
* `MeasureTheory.integral_indicatorConstLp_inv_smul`: pairing a function with the normalized
  indicator of `V` averages it over `V`.
-/

public section

open scoped ENNReal

namespace TauCeti

open MeasureTheory

/-- The average over a set `t` of the norm of the indicator of a measurable set `s` is the
proportion of `t` that `s` covers. -/
theorem setLAverage_enorm_indicator_one {X G : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup G] [One G] [NormOneClass G] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (t : Set X) :
    ⨍⁻ z in t, ‖s.indicator (1 : X → G) z‖ₑ ∂μ = μ (s ∩ t) / μ t := by
  simp_rw [eNorm_indicator_eq_indicator_eNorm, Pi.one_apply, eNorm_one]
  rw [setLAverage_eq, lintegral_indicator_const hs, one_mul, Measure.restrict_apply hs]

end TauCeti

namespace MeasureTheory

/-- Pairing a function `F` with the normalized indicator of `V` averages `F` over `V`. -/
theorem integral_indicatorConstLp_inv_smul {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {p : ℝ≥0∞} {V : Set α} (hV : MeasurableSet V) (hμV : μ V ≠ ∞) (F : α → E) :
    ∫ x, indicatorConstLp p hV hμV ((μ.real V)⁻¹ : 𝕜) x • F x ∂μ =
      ∫ x, F x ∂(ProbabilityTheory.cond μ V) := by
  have hsmul : ∫ x, indicatorConstLp p hV hμV ((μ.real V)⁻¹ : 𝕜) x • F x ∂μ =
      ∫ x, (μ.real V)⁻¹ • (indicatorConstLp p hV hμV (1 : 𝕜) x • F x) ∂μ := by
    rw [TauCeti.indicatorConstLp_eq_smul_one]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((μ.real V)⁻¹ : 𝕜) (indicatorConstLp p hV hμV (1 : 𝕜))] with x hx
    rw [hx, Pi.smul_apply, smul_assoc, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv]
  rw [hsmul, integral_smul, TauCeti.integral_indicatorConstLp_one_smul hV hμV,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

end MeasureTheory
