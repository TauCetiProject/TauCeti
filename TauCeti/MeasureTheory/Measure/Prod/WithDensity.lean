/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

/-!
# Sections and marginals of a weighted product measure

For a joint density `f` with respect to `μ.prod ν`, the density of the first marginal is
obtained by integrating out the second variable. This is the normalizer needed to turn
sections of `f` into conditional densities. Only the second reference measure must be s-finite.

## Main results

* `MeasureTheory.lintegral_indicator_prodMk`: integrating `W.indicator f` along a vertical line
  integrates `f` over the vertical section of `W`.
* `MeasureTheory.lintegral_prod_withDensity_left`: an integral for a product whose first factor has
  a density is a weighted iterated integral.
* `MeasureTheory.Measure.withDensity_prod_apply`, `MeasureTheory.Measure.fst_withDensity_prod`,
  `MeasureTheory.Measure.snd_withDensity_prod`,
  `MeasureTheory.Measure.fst_withDensity_restrict_prod`,
  `MeasureTheory.Measure.aemeasurable_setLIntegral_prodMk_preimage`
* `MeasureTheory.Measure.fst_withDensity_restrict_set_prod_apply`,
  `MeasureTheory.Measure.snd_withDensity_restrict_set_prod_apply`: for an arbitrary measure on
  `α × β`, the marginals of a density on a rectangle `S ×ˢ T`, without measurability assumptions on
  the density or the rectangle.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ≥0∞}

omit [SFinite ν] in
/-- Integrating the restriction of `f` to `W` along the vertical line through `x` integrates
`f` over the vertical section of `W`. -/
theorem lintegral_indicator_prodMk {W : Set (α × β)} (hW : MeasurableSet W) (x : α) :
    ∫⁻ y, W.indicator f (x, y) ∂ν = ∫⁻ y in Prod.mk x ⁻¹' W, f (x, y) ∂ν := by
  rw [← lintegral_indicator (measurable_prodMk_left hW)]
  exact lintegral_congr fun y ↦ (Set.indicator_comp_right (Prod.mk x) (g := f) (x := y)).symm

/-- If the first factor of a product measure has a density `w`, then an integral for the product is
an iterated integral, weighted by `w` in the first variable. -/
theorem lintegral_prod_withDensity_left {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hf : AEMeasurable f ((μ.withDensity w).prod ν)) :
    ∫⁻ p, f p ∂(μ.withDensity w).prod ν = ∫⁻ x, w x * ∫⁻ y, f (x, y) ∂ν ∂μ := by
  rw [lintegral_prod _ hf, lintegral_withDensity_eq_lintegral_mul₀' hw hf.lintegral_prod_right']
  simp only [Pi.mul_apply]

namespace Measure

/-- The mass assigned to a measurable set by a joint density is the integral of the
masses of its vertical sections. -/
theorem withDensity_prod_apply (hf : AEMeasurable f (μ.prod ν)) {s : Set (α × β)}
    (hs : MeasurableSet s) :
    (μ.prod ν).withDensity f s = ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂ν ∂μ := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_prod _ (hf.indicator hs)]
  exact lintegral_congr fun x ↦ lintegral_indicator_prodMk hs x

/-- Integrating a joint density in the second variable gives a density for the first
marginal, without a finiteness assumption on the joint law. -/
theorem fst_withDensity_prod (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).fst = μ.withDensity fun x ↦ ∫⁻ y, f (x, y) ∂ν := by
  ext s hs
  rw [fst_apply hs, withDensity_prod_apply hf (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [Set.preimage, hx]

/-- Integrating a joint density in the first variable gives a density for the second marginal,
without a finiteness assumption on the joint law. -/
theorem snd_withDensity_prod [SFinite μ] (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity fun y ↦ ∫⁻ x, f (x, y) ∂μ := by
  have hswap : ((μ.prod ν).withDensity f).map Prod.swap =
      (ν.prod μ).withDensity fun z ↦ f z.swap := by
    rw [← prod_swap (μ := μ) (ν := ν)]
    exact MeasurableEquiv.map_withDensity MeasurableEquiv.prodComm (μ.prod ν) f
  rw [← fst_map_swap, hswap, fst_withDensity_prod hf.prod_swap]
  rfl

/-- The first marginal of a joint density restricted to a measurable set `W` has as density the
integral of the joint density over the vertical sections of `W`. -/
theorem fst_withDensity_restrict_prod {W : Set (α × β)} (hW : MeasurableSet W)
    (hf : AEMeasurable f ((μ.prod ν).restrict W)) :
    (((μ.prod ν).restrict W).withDensity f).fst =
      μ.withDensity fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' W, f (x, y) ∂ν := by
  rw [← withDensity_indicator hW,
    fst_withDensity_prod ((aemeasurable_indicator_iff hW).2 hf)]
  exact congrArg _ (funext fun x ↦ lintegral_indicator_prodMk hW x)

/-- Integrating a joint density restricted to a measurable set `W` over the vertical sections of
`W` gives an a.e.-measurable function of the first variable. -/
theorem aemeasurable_setLIntegral_prodMk_preimage {W : Set (α × β)} (hW : MeasurableSet W)
    (hf : AEMeasurable f ((μ.prod ν).restrict W)) :
    AEMeasurable (fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' W, f (x, y) ∂ν) μ :=
  ((aemeasurable_indicator_iff hW).2 hf).lintegral_prod_right'.congr
    (ae_of_all _ fun x ↦ lintegral_indicator_prodMk hW x)

/-- The first marginal of the measure with density `g` on `S ×ˢ T` gives a measurable set `A` the
integral of `g` over `(A ∩ S) ×ˢ T`. No measurability of `g`, `S` or `T` is assumed. -/
theorem fst_withDensity_restrict_set_prod_apply (ρ : Measure (α × β)) (g : α × β → ℝ≥0∞)
    (S : Set α) (T : Set β) {A : Set α} (hA : MeasurableSet A) :
    ((ρ.restrict (S ×ˢ T)).withDensity g).fst A = ∫⁻ z in (A ∩ S) ×ˢ T, g z ∂ρ := by
  rw [Measure.fst, map_withDensity_restrict_apply ρ g _ measurable_fst.aemeasurable hA,
    ← Set.prod_univ,
    Set.prod_inter_prod, Set.univ_inter]

/-- The second marginal of the measure with density `g` on `S ×ˢ T` gives a measurable set `A` the
integral of `g` over `S ×ˢ (A ∩ T)`. No measurability of `g`, `S` or `T` is assumed. -/
theorem snd_withDensity_restrict_set_prod_apply (ρ : Measure (α × β)) (g : α × β → ℝ≥0∞)
    (S : Set α) (T : Set β) {A : Set β} (hA : MeasurableSet A) :
    ((ρ.restrict (S ×ˢ T)).withDensity g).snd A = ∫⁻ z in S ×ˢ (A ∩ T), g z ∂ρ := by
  rw [Measure.snd, map_withDensity_restrict_apply ρ g _ measurable_snd.aemeasurable hA,
    ← Set.univ_prod,
    Set.prod_inter_prod, Set.univ_inter]

end Measure

end MeasureTheory
