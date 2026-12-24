/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

import TauCeti.MeasureTheory.MeasurableSpace.Graph

/-!
# Measurable projection on an arbitrary measure space

The projection of a product-measurable set along a standard Borel factor is null-measurable
for every s-finite measure on the other factor. The other factor need not have a topology,
be countably generated, or separate points. For a complete s-finite measure the projection
is measurable.

The proof uses `Measurable.exists_eq_measurable_comp_prodMap` to encode the measurable set
by countably many Boolean coordinates. Only the target coordinate is replaced:
the standard Borel factor remains available for the analytic projection theorem.
Universal measurability on the Boolean coding space then pulls back along its measurable code.
This is the measurable-projection input for debut arguments, not a measurable selection theorem.

Applied to graphs, measurable projection shows that the image of a measurable set under a
measurable map is null-measurable. Hence `μ.map f s = μ (f ⁻¹' s)` holds for every set `s`, when
`μ` is an s-finite measure on a standard Borel space and `f` is an almost everywhere measurable
map to a space with measurable diagonal
(`MeasureTheory.Measure.map_apply_of_standardBorelSpace`).

## References

* D. L. Cohn, *Measure Theory*, second edition, Birkhäuser, 2013,
  Proposition 8.4.4 (measurable projection).
-/

public section

open Set MeasureTheory

namespace MeasurableSet

variable {X Ω : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Ω] {s : Set (X × Ω)} {μ : Measure Ω} [SFinite μ]

/-- Projection along a standard Borel factor is null-measurable for every s-finite
measure `μ` on the target, even when the target is an arbitrary measurable space. -/
theorem nullMeasurableSet_image_snd (hs : MeasurableSet s) :
    NullMeasurableSet (Prod.snd '' s) μ := by
  classical
  have hf : Measurable (s.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hs
  obtain ⟨q, r, g, hq, hr, hg, he⟩ := hf.exists_eq_measurable_comp_prodMap
  let A : Set (X × (ℕ → Bool)) := {p | g (q p.1, p.2) = 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (hg.comp (hq.prodMap measurable_id)) measurable_const
  have hproj : AnalyticSet (Prod.snd '' A) := hA.analyticSet_image measurable_snd
  have heq : Prod.snd '' s = r ⁻¹' (Prod.snd '' A) := by
    ext ω
    simp only [mem_image, Prod.exists, exists_eq_right, mem_preimage]
    apply exists_congr
    intro t
    have h := congr_fun he (t, ω)
    dsimp only [Function.comp_def, Prod.map] at h
    simp only [A, mem_ofPred_eq, ← h]
    simp
  rw [heq]
  exact (hproj.nullMeasurableSet (μ.map r)).preimage (hr.quasiMeasurePreserving μ)

/-- On a complete s-finite measure space the projection of a product-measurable set along a
standard Borel factor is measurable. No topological assumption on the target is needed. -/
theorem image_snd_of_complete (hs : MeasurableSet s) (μ : Measure Ω)
    [SFinite μ] [μ.IsComplete] :
    MeasurableSet (Prod.snd '' s) :=
  (hs.nullMeasurableSet_image_snd (μ := μ)).measurable_of_complete

end MeasurableSet

namespace MeasureTheory

/-- **The mass of an arbitrary set under an image measure.** If `μ` is an s-finite measure on a
standard Borel space and `f` is an almost everywhere measurable map to a space with measurable
diagonal, for example a countably separated space, then `μ.map f s = μ (f ⁻¹' s)` for every set
`s`, measurable or not. For measurable `s` this is
`MeasureTheory.Measure.map_apply_of_aemeasurable`, which needs no hypothesis on the spaces or on
`μ`. -/
theorem Measure.map_apply_of_standardBorelSpace {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableEq β] (μ : Measure α) [SFinite μ]
    {f : α → β} (hf : AEMeasurable f μ) (s : Set β) :
    μ.map f s = μ (f ⁻¹' s) := by
  wlog hm : Measurable f generalizing f
  · rw [Measure.map_congr hf.ae_eq_mk, measure_congr (hf.ae_eq_mk.preimage s)]
    exact this hf.measurable_mk.aemeasurable hf.measurable_mk
  refine le_antisymm ?_ (Measure.le_map_apply hf s)
  -- `t` is a measurable hull of `f ⁻¹' s`, so that `f '' tᶜ` does not meet `s`. This image is
  -- the projection of a measurable graph.
  let t := toMeasurable μ (f ⁻¹' s)
  have ht : MeasurableSet t := measurableSet_toMeasurable μ _
  have himage : NullMeasurableSet (f '' tᶜ) (μ.map f) := by
    rw [← image_snd_graphOn]
    exact (ht.compl.graphOn (hm.comp measurable_subtypeVal)).nullMeasurableSet_image_snd
  have hs : s ⊆ (f '' tᶜ)ᶜ := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hz (subset_toMeasurable μ _ hx)
  have hsub : f ⁻¹' (f '' tᶜ)ᶜ ⊆ t := fun z hz ↦ not_not.1 fun h ↦ hz ⟨z, h, rfl⟩
  calc μ.map f s ≤ μ.map f (f '' tᶜ)ᶜ := measure_mono hs
    _ = μ (f ⁻¹' (f '' tᶜ)ᶜ) := Measure.map_apply₀ hf himage.compl
    _ ≤ μ t := measure_mono hsub
    _ = μ (f ⁻¹' s) := measure_toMeasurable _

end MeasureTheory
