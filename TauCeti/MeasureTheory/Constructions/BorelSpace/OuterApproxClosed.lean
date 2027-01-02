/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Limits of measurable functions into spaces with approximated closed sets

Let `X` be a topological space in which the indicators of closed sets are limits of continuous
functions (`HasOuterApproxClosed`), with its Borel σ-algebra. Pointwise limits of measurable
functions into `X`, along a countably generated filter, are measurable, and almost everywhere limits
of almost everywhere measurable functions are almost everywhere measurable. Mathlib proves this for
pseudometrizable spaces, in `measurable_of_tendsto_metrizable'` and
`aemeasurable_of_tendsto_metrizable_ae`. The functions need to be measurable only eventually.

For a closed set `F` with approximating functions `φ k`, the function `φ k ∘ g` is a limit of real
functions `φ k ∘ f i`, hence measurable, and the indicator of `g ⁻¹' F` is the limit of the
`φ k ∘ g`.

## Main results

* `MeasureTheory.measurable_of_tendsto_hasOuterApproxClosed`: pointwise limits.
* `MeasureTheory.aemeasurable_of_tendsto_hasOuterApproxClosed_ae`: almost everywhere limits.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace MeasureTheory

variable {α X ι : Type*} [MeasurableSpace α] [TopologicalSpace X] [HasOuterApproxClosed X]
  [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {f : ι → α → X} {g : α → X}

/-- A pointwise limit, along a countably generated filter, of eventually measurable functions into a
Borel space whose closed sets have outer approximations is measurable. This generalizes Mathlib's
`measurable_of_tendsto_metrizable'` from pseudometrizable spaces. -/
theorem measurable_of_tendsto_hasOuterApproxClosed (hf : ∀ᶠ i in l, Measurable (f i))
    (hlim : ∀ a, Tendsto (f · a) l (𝓝 (g a))) : Measurable g := by
  obtain ⟨u, hu, hf⟩ := exists_seq_forall_of_frequently hf.frequently
  refine measurable_of_isClosed fun F hF ↦ ?_
  have h (k : ℕ) : Measurable fun a ↦ hF.apprSeq k (g a) :=
    measurable_of_tendsto_metrizable
      (fun n ↦ (hF.apprSeq k).continuous.measurable.comp (hf n))
      (tendsto_pi_nhds.2 fun a ↦ ((hF.apprSeq k).continuous.tendsto _).comp ((hlim a).comp hu))
  have hind : Measurable ((g ⁻¹' F).indicator fun _ ↦ (1 : ℝ≥0)) :=
    measurable_of_tendsto_metrizable h
      (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) (g a))
  exact (measurable_indicator_const_iff 1).1 hind

/-- An almost everywhere limit, along a countably generated filter, of eventually almost everywhere
measurable functions into a Borel space whose closed sets have outer approximations is almost
everywhere measurable. This generalizes Mathlib's `aemeasurable_of_tendsto_metrizable_ae` from
pseudometrizable spaces. -/
theorem aemeasurable_of_tendsto_hasOuterApproxClosed_ae {μ : Measure α}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hlim : ∀ᵐ a ∂μ, Tendsto (f · a) l (𝓝 (g a))) :
    AEMeasurable g μ := by
  obtain ⟨u, hu, hf⟩ := exists_seq_forall_of_frequently hf.frequently
  -- a measurable set of full measure on which everything holds
  obtain ⟨s, hs, hsm, h⟩ :=
    ((ae_all_iff.2 fun n ↦ (hf n).ae_eq_mk).and hlim).exists_measurable_mem
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact aemeasurable_restrict_of_measurable_subtype hsm <|
    measurable_of_tendsto_hasOuterApproxClosed (l := atTop)
      (.of_forall fun n ↦ (hf n).measurable_mk.comp measurable_subtypeVal)
      fun a ↦ ((h a a.property).2.comp hu).congr fun n ↦ (h a a.property).1 n

end MeasureTheory
