/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Integration against the image of a measure on a standard Borel space

Let `μ` be an s-finite measure on a standard Borel space and `p` an almost everywhere measurable
map to a space with measurable diagonal. A set `s` is null-measurable for the image measure
`μ.map p` exactly when `p ⁻¹' s` is null-measurable for `μ`, and a function `f` is almost everywhere
strongly measurable for `μ.map p` exactly when `f ∘ p` is for `μ`. Hence the change of variables
`∫ f d(μ.map p) = ∫ f ∘ p dμ` holds for every `f`, without a measurability hypothesis: if one of the
two integrands is not almost everywhere strongly measurable, neither is the other, and both
integrals are `0`.

## Main results

* `MeasureTheory.aestronglyMeasurable_map_iff_of_standardBorelSpace`: `f` is almost everywhere
  strongly measurable for `μ.map p` exactly when `f ∘ p` is for `μ`.
* `MeasureTheory.integral_map_of_standardBorelSpace`: `∫ f d(μ.map p) = ∫ f ∘ p dμ` for every `f`.
-/

public section

namespace MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} [SFinite μ] {p : Ω → X}

/-- **Strong measurability descends along maps of standard Borel spaces.** For an s-finite measure
`μ` on a standard Borel space and an almost everywhere measurable map `p`, a function `f` is almost
everywhere strongly measurable for the image measure `μ.map p` exactly when `f ∘ p` is almost
everywhere strongly measurable for `μ`. The values of `f` are in any topological space. -/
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

/-- **Change of variables without measurability of the integrand.** For an s-finite measure `μ` on
a standard Borel space and an almost everywhere measurable map `p`, the integral of any function
`f` against `μ.map p` is the integral of `f ∘ p` against `μ`. When `f` is not integrable for
`μ.map p`, both sides are `0`. -/
theorem integral_map_of_standardBorelSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : AEMeasurable p μ) (f : X → F) : ∫ x, f x ∂μ.map p = ∫ ω, f (p ω) ∂μ := by
  by_cases hf : AEStronglyMeasurable f (μ.map p)
  · exact integral_map hp hf
  · rw [integral_non_aestronglyMeasurable hf,
      integral_non_aestronglyMeasurable (f := fun ω ↦ f (p ω)) fun h ↦
        hf ((aestronglyMeasurable_map_iff_of_standardBorelSpace hp).2 h)]

end MeasureTheory
