/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Measurability under image measures

Let `p` be an almost everywhere measurable map from a standard Borel space to a space with
measurable diagonal. If the image measure is s-finite, we can check almost everywhere strong
measurability of functions and null-measurability of sets by pulling them back along `p`.
This lets us change variables without checking measurability of the integrand.
-/

public section

namespace MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} {p : Ω → X} [SFinite (μ.map p)]

/-- For an almost everywhere measurable map from a standard Borel space to a space with
measurable diagonal and s-finite image measure, a function is almost everywhere strongly
measurable for the image measure exactly when its composition with the map is so for `μ`. -/
theorem aestronglyMeasurable_map_iff_of_standardBorelSpace {F : Type*} [TopologicalSpace F]
    {f : X → F} (hp : AEMeasurable p μ) :
    AEStronglyMeasurable f (μ.map p) ↔ AEStronglyMeasurable (f ∘ p) μ := by
  refine ⟨fun h ↦ h.comp_aemeasurable hp, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Measure.eq_zero_of_isEmpty μ]
  -- outside a measurable null set `N`, `p` and `f ∘ p` agree with their measurable versions
  obtain ⟨N, hN, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hp.ae_eq_mk.and h.ae_eq_mk))
  have hN' {ω : Ω} (hω : ω ∉ N) : p ω = hp.mk p ω ∧ (f ∘ p) ω = h.mk _ ω := by
    by_contra h'
    exact hω (hN h')
  -- choose measurably a point `s x` outside `N` of the fibre of almost every `x`
  have hA : MeasurableSet {q : X × Ω | q.2 ∈ Nᶜ ∧ hp.mk p q.2 = q.1} :=
    (measurable_snd hNm.compl).inter
      (measurableSet_eq_fun (hp.measurable_mk.comp measurable_snd) measurable_fst)
  obtain ⟨s, hs, hsA⟩ := hA.exists_measurable_ae_uniformization (μ.map p)
  refine ⟨h.mk _ ∘ s, h.stronglyMeasurable_mk.comp_measurable hs, ?_⟩
  have hx : ∀ᵐ x ∂μ.map p, x ∈ Prod.fst '' {q : X × Ω | q.2 ∈ Nᶜ ∧ hp.mk p q.2 = q.1} := by
    rw [ae_iff, Measure.map_apply_of_standardBorelSpace μ hp]
    refine measure_mono_null (fun ω hω ↦ ?_) hN0
    by_contra hωN
    exact hω ⟨(p ω, ω), ⟨hωN, (hN' hωN).1.symm⟩, rfl⟩
  filter_upwards [hsA, hx] with x h1 h2
  obtain ⟨h3, h4⟩ := h1 h2
  have h5 := (hN' h3).2
  rwa [Function.comp_apply, (hN' h3).1, h4] at h5

/-- Under the same standard Borel and measurable diagonal assumptions, a set is null-measurable
for the s-finite image measure exactly when its preimage is null-measurable for `μ`. -/
theorem nullMeasurableSet_map_iff_of_standardBorelSpace (hp : AEMeasurable p μ) {s : Set X} :
    NullMeasurableSet s (μ.map p) ↔ NullMeasurableSet (p ⁻¹' s) μ := by
  simpa only [aestronglyMeasurable_iff_aemeasurable, ← Set.indicator_comp_right, Function.comp_def,
    aemeasurable_indicator_const_iff] using
    aestronglyMeasurable_map_iff_of_standardBorelSpace (f := s.indicator fun _ ↦ (1 : ℝ)) hp

end MeasureTheory
