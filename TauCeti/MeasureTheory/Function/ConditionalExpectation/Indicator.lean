/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional expectations on conditioning events

On a conditioning event where an integrable function is already measurable for the conditioning
σ-algebra, its conditional expectation is the function itself
(`MeasureTheory.condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator`).

On a finite measure space, integrating the conditional expectation of an event's
indicator over a conditioning event recovers the mass of their intersection.
Consequently, equal conditional probabilities give equal masses on conditioning events.
The tested events may be null measurable. These identities connect conditional
expectations to restricted laws.
-/

public section

open MeasureTheory Set

/-- Let `A` be an event of `𝓖` such that the restriction of an integrable function `f` to `A` is
almost everywhere strongly `𝓖`-measurable. Then the conditional expectation of `f` given `𝓖` is
almost everywhere equal to `f` on `A`. -/
theorem MeasureTheory.condExp_ae_eq_restrict_of_aestronglyMeasurable_indicator {Ω E : Type*}
    {𝓖 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hm : 𝓖 ≤ mΩ) [SigmaFinite (μ.trim hm)] {f : Ω → E} (hf : Integrable f μ)
    {A : Set Ω} (hA : MeasurableSet[𝓖] A) (hfA : AEStronglyMeasurable[𝓖] (A.indicator f) μ) :
    μ[f | 𝓖] =ᵐ[μ.restrict A] f := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (hm _ hA)]
  exact (condExp_indicator hf hA).symm.trans
    (condExp_of_aestronglyMeasurable' hm hfA (hf.indicator (hm _ hA)))

namespace TauCeti

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integrating a conditional probability over a conditioning event recovers the
measure of the intersection, even when the tested event is only null measurable. -/
theorem setIntegral_condExp_indicator_one (hm : m ≤ mΩ) {A s : Set Ω}
    (hA : NullMeasurableSet A μ) (hs : MeasurableSet[m] s) :
    ∫ ω in s, μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = μ.real (A ∩ s) := by
  rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator₀ hA) hs,
    integral_indicator₀ (hA.mono Measure.restrict_le_self), setIntegral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply₀ (hA.mono Measure.restrict_le_self)]

/-- Equal conditional probabilities give equal masses after intersection with any
conditioning event. -/
theorem measure_inter_eq_of_condExp_indicator_ae_eq (hm : m ≤ mΩ) {A B s : Set Ω}
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (h : μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | m]) (hs : MeasurableSet[m] s) :
    μ (A ∩ s) = μ (B ∩ s) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  have heq := integral_congr_ae (ae_restrict_of_ae h (s := s))
  rwa [setIntegral_condExp_indicator_one hm hA hs,
    setIntegral_condExp_indicator_one hm hB hs] at heq

end TauCeti
