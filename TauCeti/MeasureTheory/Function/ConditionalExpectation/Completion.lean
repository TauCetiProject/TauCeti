/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Conditional expectations across completion

Completing the ambient measure does not change conditional expectations onto an original
sub-σ-algebra. Adjoining all ambient null sets to that sub-σ-algebra likewise leaves the
conditional expectation unchanged almost everywhere. These identities allow martingale
identities to be transported to a completed stochastic basis without identifying its
measurable space with the original one.

The two completion-invariance identities `condExp_completion` and
`condExp_eventuallyMeasurableSpace_completion` need no sigma-finiteness, measurability or
integrability hypothesis, consistently with the zero convention for conditional expectations of
nonintegrable functions and onto σ-algebras on which the measure is not sigma-finite. Null
augmentation also preserves `lpMeas` for complete normed spaces at every exponent, without
finiteness assumptions on the measure.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

/- Carrier convention for the completion proofs below: Mathlib defines
NullMeasurableSpace Ω μ to be the type synonym Ω, and its instMeasurableSpace is
exactly eventuallyMeasurableSpace m₀ (ae μ). Thus μ.completion can be used as an
@Measure Ω (eventuallyMeasurableSpace m₀ (ae μ)) without a cast or a measure map.
The explicit ambient-space arguments below use this definitional identification;
they do not identify the original measurable space m₀ with its completion. -/

namespace MeasureTheory.Measure

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

/-- The completion of a finite measure is finite. -/
instance completion.isFiniteMeasure (μ : Measure Ω) [IsFiniteMeasure μ] :
    @IsFiniteMeasure (NullMeasurableSpace Ω μ) _ μ.completion :=
  ⟨lt_of_eq_of_lt (μ.completion_apply Set.univ) (measure_lt_top μ Set.univ)⟩

/-- Trimming the completed measure to an original sub-σ-algebra recovers the original trim. -/
theorem trim_completion (μ : Measure Ω) (hm : m ≤ m₀) :
    @Measure.trim Ω m (eventuallyMeasurableSpace m₀ (ae μ)) μ.completion
      (hm.trans le_eventuallyMeasurableSpace) = μ.trim hm := by
  apply @Measure.ext Ω m
  intro s hs
  rw [@trim_measurableSet_eq Ω m (eventuallyMeasurableSpace m₀ (ae μ))
    μ.completion s _ hs, trim_measurableSet_eq _ hs]
  exact μ.completion_apply s

/-- The identity from the completed ambient space to the original space preserves measure. -/
theorem measurePreserving_id_completion (μ : Measure Ω) :
    @MeasurePreserving Ω Ω (eventuallyMeasurableSpace m₀ (ae μ)) m₀
      id μ.completion μ := by
  have hmeas := @measurable_id'' Ω m₀ (eventuallyMeasurableSpace m₀ (ae μ))
    le_eventuallyMeasurableSpace
  refine @MeasurePreserving.mk Ω Ω (eventuallyMeasurableSpace m₀ (ae μ)) m₀
    id μ.completion μ hmeas ?_
  rw [← @trim_eq_map Ω m₀ (eventuallyMeasurableSpace m₀ (ae μ)) μ.completion
    le_eventuallyMeasurableSpace, μ.trim_completion le_rfl, trim_eq_self]

end MeasureTheory.Measure

namespace TauCeti.MeasureTheory

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}

/-- Completion of the ambient measure preserves conditional expectation onto an original
sub-σ-algebra. If `f` is not almost everywhere strongly measurable, both sides are `0`. -/
theorem condExp_completion (hm : m ≤ m₀) :
    @condExp Ω E m (eventuallyMeasurableSpace m₀ (ae μ)) _ _ μ.completion f
      =ᵐ[μ] μ[f | m] := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · have hc : @condExp Ω E m (eventuallyMeasurableSpace m₀ (ae μ)) _ _ μ.completion f = 0 :=
      condExp_of_not_integrable fun h ↦ by
        obtain ⟨g, hg, hfg⟩ := h.aestronglyMeasurable
        exact hf <| aestronglyMeasurable_eventuallyMeasurableSpace_iff.1
          ⟨g, hg, hfg.filter_mono μ.ae_completion.ge⟩
    rw [hc, condExp_of_not_integrable fun h ↦ hf h.aestronglyMeasurable]
  by_cases hσ : SigmaFinite (μ.trim hm)
  · have h := MeasurePreserving.condExp_comap (mα := eventuallyMeasurableSpace m₀ (ae μ))
      (mβ := m₀) μ.measurePreserving_id_completion hm hf
    convert h using 1
    · exact μ.ae_completion.symm
    · simp only [Function.comp_id, MeasurableSpace.comap_id]
    · simp only [Function.comp_id]
  · have hσ' : ¬SigmaFinite (@Measure.trim Ω m (eventuallyMeasurableSpace m₀ (ae μ))
        μ.completion (hm.trans le_eventuallyMeasurableSpace)) := by
      rwa [μ.trim_completion hm]
    rw [condExp_of_not_sigmaFinite (hm.trans le_eventuallyMeasurableSpace) hσ',
      condExp_of_not_sigmaFinite hm hσ]

/-- Completing the ambient space and adjoining its null sets to the conditioning σ-algebra
preserves conditional expectation. The augmentation uses ambient null sets, not merely null
sets measurable in the original sub-σ-algebra. -/
theorem condExp_eventuallyMeasurableSpace_completion (hm : m ≤ m₀) :
    @condExp Ω E (eventuallyMeasurableSpace m (ae μ))
      (eventuallyMeasurableSpace m₀ (ae μ)) _ _ μ.completion f =ᵐ[μ] μ[f | m] := by
  have hle : eventuallyMeasurableSpace m (ae μ) ≤
      eventuallyMeasurableSpace m₀ (ae μ) := by
    rintro s ⟨t, ht, hst⟩
    exact ⟨t, hm t ht, hst⟩
  -- Use the carrier/instance identification above, retaining the completed σ-algebra.
  let ν : @Measure Ω (eventuallyMeasurableSpace m₀ (ae μ)) := μ.completion
  have hce := condExp_ae_eq_of_forall_exists_ae_eq (μ := ν) (f := f)
    (m₁ := m) (m₂ := eventuallyMeasurableSpace m (ae μ))
    le_eventuallyMeasurableSpace hle
    fun _ ⟨t, ht, hst⟩ => ⟨t, ht, hst.filter_mono μ.ae_completion.le⟩
  exact (hce.filter_mono μ.ae_completion.ge).trans (condExp_completion hm)

/-- Adjoining ambient null sets does not change the almost everywhere measurable `Lᵖ` classes
with values in a complete normed space. This holds at every exponent and needs no finiteness
assumption or inclusion between the two original σ-algebras. -/
theorem lpMeas_eventuallyMeasurableSpace {F 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (p : ℝ≥0∞) :
    lpMeas F 𝕜 (eventuallyMeasurableSpace m (ae μ)) p μ = lpMeas F 𝕜 m p μ := by
  ext ξ
  simp only [mem_lpMeas_iff_aestronglyMeasurable,
    aestronglyMeasurable_eventuallyMeasurableSpace_iff]

end TauCeti.MeasureTheory
