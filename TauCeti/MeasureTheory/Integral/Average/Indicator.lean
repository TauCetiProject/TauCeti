/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The average of an indicator

The average over a set `t` of the norm of the indicator of a measurable set `s`, with value `1`,
is the proportion `μ (s ∩ t) / μ t` of `t` that `s` covers. No assumption is made on `t`: when
`μ t` is `0` or `∞` both sides follow the conventions of `ENNReal` division.

## Main results

* `TauCeti.setLAverage_enorm_indicator_one`: `⨍⁻_t ‖1_s‖ₑ ∂μ = μ (s ∩ t) / μ t`.
* `TauCeti.setIntegral_measureRatio_mul_of_eqOn`: a covered-mass ratio reproduces the integral
  of a constant-on-`s` integrand over the part covered by `t`, including zero-mass sets.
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

/-- If `f` is constant on a finite-measure set `s`, weighting it by the fraction of `s`
covered by `t` reproduces its integral over `s ∩ t`. This includes the zero-mass case,
where the ratio is `0 / 0 = 0`. -/
theorem setIntegral_measureRatio_mul_of_eqOn {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞) {f : X → ℝ} {c : ℝ} (hf : Set.EqOn f (fun _ ↦ c) s) :
    ∫ x in s, μ.real (s ∩ t) / μ.real s * f x ∂μ = ∫ x in s, t.indicator f x ∂μ := by
  rw [MeasureTheory.setIntegral_indicator ht,
    MeasureTheory.setIntegral_congr_fun hs
      (g := fun _ ↦ μ.real (s ∩ t) / μ.real s * c) (fun x hx ↦ by rw [hf hx]),
    MeasureTheory.setIntegral_congr_fun (hs.inter ht) (g := fun _ ↦ c)
      (fun x hx ↦ hf hx.1), MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul]
  rcases eq_or_ne (μ.real s) 0 with h0 | h0
  · have : μ.real (s ∩ t) = 0 := le_antisymm
      (h0 ▸ MeasureTheory.measureReal_mono Set.inter_subset_left hμs)
      MeasureTheory.measureReal_nonneg
    simp [h0, this]
  · field_simp

end TauCeti
