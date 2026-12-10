/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# The average of an indicator

The average over a set `t` of the norm of the indicator of a measurable set `s`, with value `1`,
is the proportion `μ (s ∩ t) / μ t` of `t` that `s` covers. No assumption is made on `t`: when
`μ t` is `0` or `∞` both sides follow the conventions of `ENNReal` division.

Likewise, for a measurable set `t` of finite measure, the average over an arbitrary set `s` of the
`Lᵖ` class `𝟙_t x` of an indicator is `(μ.real s)⁻¹ • μ.real (t ∩ s) • x`, with the real-valued
measures `μ.real`, so that the factor `(μ.real s)⁻¹` is `0` when `μ s` is `0` or `∞`. In particular
it is `x` over `s = t` when `0 < μ t`, and `0` over a set disjoint from `t`.

## Main results

* `TauCeti.setLAverage_enorm_indicator_one`: `⨍⁻_t ‖1_s‖ₑ ∂μ = μ (s ∩ t) / μ t`.
* `TauCeti.setAverage_indicatorConstLp`: `⨍_s 𝟙_t x ∂μ = (μ.real s)⁻¹ • μ.real (t ∩ s) • x` for
  the indicator class `𝟙_t x` in `Lᵖ` of a measurable set `t` of finite measure.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- The average over a set `t` of the norm of the indicator of a measurable set `s` is the
proportion of `t` that `s` covers. -/
theorem setLAverage_enorm_indicator_one {X G : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup G] [One G] [NormOneClass G] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (t : Set X) :
    ⨍⁻ z in t, ‖s.indicator (1 : X → G) z‖ₑ ∂μ = μ (s ∩ t) / μ t := by
  simp_rw [eNorm_indicator_eq_indicator_eNorm, Pi.one_apply, eNorm_one]
  rw [setLAverage_eq, lintegral_indicator_const hs, one_mul, Measure.restrict_apply hs]

/-- For a measurable set `t` of finite measure, the average over any set `s` of the indicator class
`𝟙_t x` in `Lᵖ` is `(μ.real s)⁻¹ • μ.real (t ∩ s) • x`. -/
theorem setAverage_indicatorConstLp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} {t : Set X}
    (s : Set X) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : E) :
    ⨍ a in s, indicatorConstLp p ht hμt x a ∂μ = (μ.real s)⁻¹ • μ.real (t ∩ s) • x := by
  rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn),
    setIntegral_indicator ht, setIntegral_const, Set.inter_comm]

end TauCeti
