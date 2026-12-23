/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sections and marginals of a weighted product measure

For a joint density `f` with respect to `μ.prod ν`, the density of the first marginal is
obtained by integrating out the second variable. This is the normalizer needed to turn
sections of `f` into conditional densities. Only the second reference measure must be s-finite.

## Main results

* `MeasureTheory.lintegral_indicator_prodMk`: integrating `W.indicator f` along a vertical line
  integrates `f` over the vertical section of `W`.
* `MeasureTheory.Measure.withDensity_prod_apply`, `MeasureTheory.Measure.fst_withDensity_prod`,
  `MeasureTheory.Measure.fst_withDensity_restrict_prod`,
  `MeasureTheory.Measure.fst_restrict_prod`,
  `MeasureTheory.Measure.aemeasurable_setLIntegral_prodMk_preimage`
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

/-- The first marginal of a joint density restricted to a measurable set `W` has as density the
integral of the joint density over the vertical sections of `W`. -/
theorem fst_withDensity_restrict_prod {W : Set (α × β)} (hW : MeasurableSet W)
    (hf : AEMeasurable f ((μ.prod ν).restrict W)) :
    (((μ.prod ν).restrict W).withDensity f).fst =
      μ.withDensity fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' W, f (x, y) ∂ν := by
  rw [← withDensity_indicator hW,
    fst_withDensity_prod ((aemeasurable_indicator_iff hW).2 hf)]
  exact congrArg _ (funext fun x ↦ lintegral_indicator_prodMk hW x)

/-- The first marginal of a product measure restricted to a measurable set `W` has density
`x ↦ ν (Prod.mk x ⁻¹' W)`, the mass of the vertical section of `W`. -/
theorem fst_restrict_prod {W : Set (α × β)} (hW : MeasurableSet W) :
    ((μ.prod ν).restrict W).fst = μ.withDensity fun x ↦ ν (Prod.mk x ⁻¹' W) := by
  simpa using fst_withDensity_restrict_prod (μ := μ) (ν := ν) (f := 1) hW aemeasurable_one

/-- Integrating a joint density restricted to a measurable set `W` over the vertical sections of
`W` gives an a.e.-measurable function of the first variable. -/
theorem aemeasurable_setLIntegral_prodMk_preimage {W : Set (α × β)} (hW : MeasurableSet W)
    (hf : AEMeasurable f ((μ.prod ν).restrict W)) :
    AEMeasurable (fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' W, f (x, y) ∂ν) μ :=
  ((aemeasurable_indicator_iff hW).2 hf).lintegral_prod_right'.congr
    (ae_of_all _ fun x ↦ lintegral_indicator_prodMk hW x)

end Measure

end MeasureTheory
