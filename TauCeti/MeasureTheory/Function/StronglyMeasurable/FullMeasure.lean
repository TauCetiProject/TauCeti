/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Strong measurability on a set of full measure

We push each finite piece of the source measure to the target. Compact exhaustion
there avoids separation and countability assumptions on the source.
-/

public section

open MeasureTheory Set TopologicalSpace

/-- If a function is continuous on a set of full measure for a σ-finite measure inner
regular on sets of finite measure, it is a.e. strongly measurable. Compared with
`ContinuousOn.aestronglyMeasurable_of_sigmaFinite`, the source need only have measurable
opens and the given set need only have null complement. -/
theorem ContinuousOn.aestronglyMeasurable_of_ae_mem {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [PseudoMetrizableSpace β]
    {μ : Measure α} [μ.InnerRegularCompactLTTop] [SigmaFinite μ]
    {f : α → β} {s : Set α} (hf : ContinuousOn f s) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    AEStronglyMeasurable f μ := by
  borelize β
  have hm := hf.aemeasurable₀ (NullMeasurableSet.of_null hs).of_compl
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets μ,
    aestronglyMeasurable_iUnion_iff]
  intro n
  let ν := μ.restrict (spanningSets μ n)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ n).ne
  have : (ν.map f).InnerRegular :=
    Measure.InnerRegular.map_of_continuousOn hm.restrict hf (ae_restrict_of_ae hs)
  have hi : AEStronglyMeasurable (id : β → β) (ν.map f) := by
    rw [← Measure.restrict_univ (μ := ν.map f)]
    exact continuous_id.continuousOn.aestronglyMeasurable_of_sigmaFinite .univ
  exact hi.comp_aemeasurable hm.restrict
