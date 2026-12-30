/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Graph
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
integrals are `0`. The same change of variables holds for the lower Lebesgue integral of every
function with values in `[0, ∞]`, and gives the image of a measure whose density is a function of
`p`.

## Main results

* `MeasureTheory.nullMeasurableSet_map_iff_of_standardBorelSpace`: `s` is null-measurable for
  `μ.map p` exactly when `p ⁻¹' s` is for `μ`.
* `MeasureTheory.aestronglyMeasurable_map_iff_of_standardBorelSpace`: `f` is almost everywhere
  strongly measurable for `μ.map p` exactly when `f ∘ p` is for `μ`.
* `MeasureTheory.lintegral_map_of_standardBorelSpace`: `∫⁻ f d(μ.map p) = ∫⁻ f ∘ p dμ` for every
  `f`.
* `MeasureTheory.Measure.map_withDensity_comp_of_standardBorelSpace`: the image of the measure with
  density `g ∘ p` has density `g` with respect to `μ.map p`, for every `g`.
* `MeasureTheory.integral_map_of_standardBorelSpace`: `∫ f d(μ.map p) = ∫ f ∘ p dμ` for every `f`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} [SFinite μ] {p : Ω → X}

/-- The image of a measurable set under a measurable map is null-measurable. -/
private theorem nullMeasurableSet_image (hp : Measurable p) {t : Set Ω} (ht : MeasurableSet t) :
    NullMeasurableSet (p '' t) (μ.map p) := by
  rw [← image_snd_graphOn]
  exact (ht.graphOn (hp.comp measurable_subtypeVal)).nullMeasurableSet_image_snd

/-- **Null-measurability descends along maps of standard Borel spaces.** For an s-finite measure `μ`
on a standard Borel space and an almost everywhere measurable map `p`, a set `s` is null-measurable
for the image measure `μ.map p` exactly when `p ⁻¹' s` is null-measurable for `μ`. -/
theorem nullMeasurableSet_map_iff_of_standardBorelSpace (hp : AEMeasurable p μ) {s : Set X} :
    NullMeasurableSet s (μ.map p) ↔ NullMeasurableSet (p ⁻¹' s) μ := by
  refine ⟨fun h ↦ h.preimage ⟨hp, .rfl⟩, fun h ↦ ?_⟩
  wlog hm : Measurable p generalizing p
  · rw [Measure.map_congr hp.ae_eq_mk]
    exact this hp.measurable_mk.aemeasurable (h.congr (hp.ae_eq_mk.preimage s)) hp.measurable_mk
  -- `p ⁻¹' s` has a measurable subset `t` of full measure, whose image is null-measurable
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  have himage : NullMeasurableSet (p '' t) (μ.map p) := nullMeasurableSet_image hm ht
  have hnull : (μ.map p) (s \ p '' t) = 0 := by
    rw [Measure.map_apply_of_standardBorelSpace μ hp, preimage_sdiff]
    exact measure_mono_null (sdiff_subset_sdiff_right (subset_preimage_image p t))
      (ae_eq_set.1 hae).2
  have hsub : p '' t \ s = ∅ := sdiff_eq_empty.2 (image_subset_iff.2 hts)
  exact himage.congr (ae_eq_set.2 ⟨by rw [hsub, measure_empty], hnull⟩)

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

/-- **Change of variables for the lower integral of an arbitrary function.** For an s-finite measure
`μ` on a standard Borel space and an almost everywhere measurable map `p`, the lower Lebesgue
integral of any function `f` against `μ.map p`, measurable or not, is that of `f ∘ p` against
`μ`. -/
theorem lintegral_map_of_standardBorelSpace (hp : AEMeasurable p μ) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.map p = ∫⁻ ω, f (p ω) ∂μ := by
  wlog hm : Measurable p generalizing p
  · rw [Measure.map_congr hp.ae_eq_mk, this hp.measurable_mk.aemeasurable hp.measurable_mk]
    exact lintegral_congr_ae (hp.ae_eq_mk.mono fun ω hω ↦ by simp only [hω])
  refine le_antisymm (lintegral_map_le f hp) ?_
  obtain ⟨k, hk, hkf, hkint⟩ := exists_measurable_le_lintegral_eq μ fun ω ↦ f (p ω)
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  have : Countable S := hS.to_subtype
  -- the function `K` is almost everywhere measurable, `K ≤ f` and `k ≤ K ∘ p`
  let K : X → ℝ≥0∞ := fun x ↦ ⨆ c : S, (p '' {ω | c.val ≤ k ω}).indicator (fun _ ↦ c.val) x
  have hK : AEMeasurable K (μ.map p) := .iSup fun c ↦
    aemeasurable_const.indicator₀
      (nullMeasurableSet_image hm (measurableSet_le measurable_const hk))
  have hKf : K ≤ f := fun x ↦ iSup_le fun c ↦ indicator_apply_le fun hx ↦ by
    obtain ⟨ω, hω, rfl⟩ := hx
    exact hω.trans (hkf ω)
  have hkK (ω : Ω) : k ω ≤ K (p ω) := le_of_forall_lt fun b hb ↦ by
    obtain ⟨c, hcS, hbc, hck⟩ := hSd.exists_between hb
    refine hbc.trans_le (le_iSup_of_le ⟨c, hcS⟩ ?_)
    rw [indicator_of_mem (mem_image_of_mem p hck.le)]
  calc ∫⁻ ω, f (p ω) ∂μ = ∫⁻ ω, k ω ∂μ := hkint
    _ ≤ ∫⁻ ω, K (p ω) ∂μ := lintegral_mono hkK
    _ = ∫⁻ x, K x ∂μ.map p := (lintegral_map' hK hp).symm
    _ ≤ ∫⁻ x, f x ∂μ.map p := lintegral_mono hKf

/-- **Densities under a map of standard Borel spaces.** For an s-finite measure `μ` on a standard
Borel space, an almost everywhere measurable map `p` and any function `g`, measurable or not, the
image under `p` of the measure with density `g ∘ p` with respect to `μ` has density `g` with respect
to `μ.map p`. -/
theorem Measure.map_withDensity_comp_of_standardBorelSpace (hp : AEMeasurable p μ) (g : X → ℝ≥0∞) :
    (μ.withDensity fun ω ↦ g (p ω)).map p = (μ.map p).withDensity g := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply', withDensity_apply _ hs, Measure.restrict_map_of_aemeasurable hp hs,
    lintegral_map_of_standardBorelSpace hp.restrict]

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
