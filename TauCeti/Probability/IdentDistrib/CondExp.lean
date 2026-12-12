/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Conditional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional laws and conditional probabilities

On a finite measure space, two variables have the same conditional law precisely when
the conditional expectations of the indicators of their preimages agree. The target
measurable space is arbitrary: no regular conditional distribution is needed.

This criterion allows conditional-law identities to be combined with conditional
independence, which is expressed by products of conditional probabilities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 321–328.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω α : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α]
  {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → α}

/-- On a finite measure space, equality of conditional laws is equivalent to equality
of all conditional probabilities. No countability assumption on the target is needed. -/
theorem condIdentDistrib_iff_condExp_indicator (hm : m ≤ mΩ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    CondIdentDistrib m f g μ ↔ ∀ t, MeasurableSet t →
      μ[(f ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
        μ[(g ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | m] := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ condIdentDistrib_iff.2 fun s hs ↦ ?_⟩
  · apply ae_eq_condExp_of_forall_setIntegral_eq hm
      ((integrable_const (1 : ℝ)).indicator₀ (hg.nullMeasurableSet_preimage ht))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) _
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hm
      ((integrable_const (1 : ℝ)).indicator₀ (hf.nullMeasurableSet_preimage ht)) hs,
      integral_indicator₀ (hf.restrict.nullMeasurableSet_preimage ht),
      integral_indicator₀ (hg.restrict.nullMeasurableSet_preimage ht),
      setIntegral_const, setIntegral_const]
    congr 1
    exact congrArg ENNReal.toReal ((condIdentDistrib_iff.1 h s hs).measure_mem_eq ht)
  · refine ⟨hf.restrict, hg.restrict, ?_⟩
    ext t ht
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    have heq := integral_congr_ae (ae_restrict_of_ae (h t ht) (s := s))
    rw [setIntegral_condExp hm
      ((integrable_const (1 : ℝ)).indicator₀ (hf.nullMeasurableSet_preimage ht)) hs,
      setIntegral_condExp hm
        ((integrable_const (1 : ℝ)).indicator₀ (hg.nullMeasurableSet_preimage ht)) hs,
      integral_indicator₀ (hf.restrict.nullMeasurableSet_preimage ht),
      integral_indicator₀ (hg.restrict.nullMeasurableSet_preimage ht),
      setIntegral_const, setIntegral_const] at heq
    simpa only [Measure.map_apply_of_aemeasurable hf.restrict ht,
      Measure.map_apply_of_aemeasurable hg.restrict ht,
      smul_eq_mul, mul_one, measureReal_def] using heq

end TauCeti
