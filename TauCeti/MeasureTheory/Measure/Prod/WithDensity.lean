/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sections and marginals of a weighted product measure

For a joint density `f` with respect to `μ.prod ν`, the density of the first marginal is
obtained by integrating out the second variable. This is the normalizer needed to turn
sections of `f` into conditional densities. Only the second reference measure must be s-finite.
The density of the second marginal integrates out the first variable; it needs both reference
measures s-finite, to exchange the order of integration.

On a group `G` with a right-invariant s-finite measure `ν`, a measurable map `f : α → G` gives the
skew translation `(x, z) ↦ (x, z + f x)`. It carries `μ.prod (ν.withDensity ρ)`, the law of a pair
`(x, η)` with `η` independent of `x` and of density `ρ`, to the joint density `ρ (y - f x)`. Its
second marginal is the law of `η + f x`, with density `y ↦ ∫ ρ (y - f x) dμ(x)` for an s-finite
`μ`, finite for almost every `y` when `μ` is finite and `ρ` integrable.

## Main results

* `MeasureTheory.lintegral_indicator_prodMk`: integrating `W.indicator f` along a vertical line
  integrates `f` over the vertical section of `W`.
* `MeasureTheory.Measure.withDensity_prod_apply`, `MeasureTheory.Measure.fst_withDensity_prod`,
  `MeasureTheory.Measure.snd_withDensity_prod`: masses and marginals of a joint density.
* `MeasureTheory.Measure.fst_withDensity_restrict_prod`,
  `MeasureTheory.Measure.aemeasurable_setLIntegral_prodMk_preimage`: the first marginal of a joint
  density restricted to a measurable set.
* `MeasureTheory.Measure.quasiMeasurePreserving_sub_comp_fst`, `AEMeasurable.comp_sub_comp_fst`:
  `(x, y) ↦ y - f x` is quasi-measure-preserving from `μ.prod ν` to `ν`.
* `MeasureTheory.Measure.map_skew_add_prod_withDensity`: the joint density `ρ (y - f x)` of the
  pair `(x, η + f x)`.
* `MeasureTheory.Measure.map_add_prod_withDensity`: the density `y ↦ ∫ ρ (y - f x) dμ(x)` of
  `η + f x`.
* `MeasureTheory.Measure.ae_lintegral_sub_ne_top`: this density is finite almost everywhere.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

section Marginals

variable {β : Type*} [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
  {f : α × β → ℝ≥0∞}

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

/-- Integrating a joint density in the first variable gives a density for the second
marginal, without a finiteness assumption on the joint law. -/
theorem snd_withDensity_prod [SFinite μ] (hf : AEMeasurable f (μ.prod ν)) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity fun y ↦ ∫⁻ x, f (x, y) ∂μ := by
  ext s hs
  rw [snd_apply hs, withDensity_prod_apply hf (measurable_snd hs), withDensity_apply _ hs]
  have hfs := hf.restrict (s := Set.univ ×ˢ s)
  rw [← prod_restrict, restrict_univ] at hfs
  -- `Function.uncurry fun x y ↦ f (x, y)` is `f` up to eta for pairs
  exact lintegral_lintegral_swap (f := fun x y ↦ f (x, y)) hfs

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

end Measure

end Marginals

namespace Measure

section Skew

variable {G : Type*} [MeasurableSpace G] [AddGroup G] {ν : Measure G} [SFinite ν]
  [ν.IsAddRightInvariant]

variable (ν) in
/-- For a right-invariant s-finite measure `ν` and a measurable `f`, the map `(x, y) ↦ y - f x`
is quasi-measure-preserving from `μ.prod ν` to `ν`: each of its sections is a translation. -/
theorem quasiMeasurePreserving_sub_comp_fst [MeasurableAdd G] [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : Measurable f) :
    QuasiMeasurePreserving (fun p : α × G ↦ p.2 - f p.1) (μ.prod ν) ν := by
  have hq : Measurable fun p : α × G ↦ p.2 - f p.1 := measurable_snd.sub (hf.comp measurable_fst)
  refine ⟨hq.aemeasurable, AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hx (x : α) : ν (Prod.mk x ⁻¹' ((fun p : α × G ↦ p.2 - f p.1) ⁻¹' s)) = 0 := by
    simpa only [Set.preimage_preimage, sub_eq_add_neg] using
      (measure_preimage_add_right ν (-f x) s).trans hs0
  rw [map_apply hq hs, prod_apply (hq hs)]
  simp [hx]

/-- An almost everywhere measurable `ρ` on `G` gives an almost everywhere measurable joint function
`(x, y) ↦ ρ (y - f x)` for `μ.prod ν`. -/
theorem _root_.AEMeasurable.comp_sub_comp_fst [MeasurableAdd G] [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : Measurable f) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    AEMeasurable (fun p : α × G ↦ ρ (p.2 - f p.1)) (μ.prod ν) :=
  hρ.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_comp_fst ν μ hf)

/-- **The joint law of `(x, η + f x)`.** For a right-invariant s-finite measure `ν`, the skew
translation `(x, z) ↦ (x, z + f x)` carries `μ.prod (ν.withDensity ρ)` to `μ.prod ν` weighted by
the joint density `ρ (y - f x)`. -/
theorem map_skew_add_prod_withDensity [MeasurableAdd₂ G] [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : Measurable f) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    (μ.prod (ν.withDensity ρ)).map (fun p ↦ (p.1, p.2 + f p.1)) =
      (μ.prod ν).withDensity fun p ↦ ρ (p.2 - f p.1) := by
  have hS : Measurable fun p : α × G ↦ (p.1, p.2 + f p.1) :=
    measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  have hh := hρ.comp_sub_comp_fst μ hf
  refine ext_of_lintegral _ fun φ hφ ↦ ?_
  have hφS : Measurable fun p : α × G ↦ φ (p.1, p.2 + f p.1) := hφ.comp hS
  rw [lintegral_map hφ hS, lintegral_withDensity_eq_lintegral_mul₀ hh hφ.aemeasurable,
    prod_withDensity_right₀ hρ,
    lintegral_withDensity_eq_lintegral_mul₀ hρ.comp_snd hφS.aemeasurable,
    lintegral_prod _ (hρ.comp_snd.mul hφS.aemeasurable),
    lintegral_prod _ (hh.mul hφ.aemeasurable)]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_sub_right_eq_self _ (f x)]
  simp only [Pi.mul_apply, sub_add_cancel]

/-- **The law of `η + f x`.** For a right-invariant s-finite measure `ν` and an s-finite `μ`, the
image of `μ.prod (ν.withDensity ρ)` under `(x, z) ↦ z + f x` is `ν` weighted by
`y ↦ ∫ ρ (y - f x) dμ(x)`. -/
theorem map_add_prod_withDensity [MeasurableAdd₂ G] [MeasurableSub₂ G] (μ : Measure α)
    [SFinite μ] {f : α → G} (hf : Measurable f) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    (μ.prod (ν.withDensity ρ)).map (fun p ↦ p.2 + f p.1) =
      ν.withDensity fun y ↦ ∫⁻ x, ρ (y - f x) ∂μ := by
  have hT : Measurable fun p : α × G ↦ p.2 + f p.1 := measurable_snd.add (hf.comp measurable_fst)
  rw [← snd_map_prodMk measurable_fst hT, map_skew_add_prod_withDensity μ hf hρ,
    snd_withDensity_prod (hρ.comp_sub_comp_fst μ hf)]

/-- **The law of `η + f x` has a finite density almost everywhere.** If `μ` is finite and `ρ` has
finite integral, then `y ↦ ∫ ρ (y - f x) dμ(x)` is finite for `ν`-almost every `y`: its integral
is `μ univ * ∫ ρ dν`. -/
theorem ae_lintegral_sub_ne_top [MeasurableAdd₂ G] [MeasurableSub₂ G] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : Measurable f) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) : ∀ᵐ y ∂ν, ∫⁻ x, ρ (y - f x) ∂μ ≠ ∞ := by
  refine (ae_lt_top' (hρ.comp_sub_comp_fst μ hf).lintegral_prod_left' (ne_of_lt ?_)).mono
    fun y hy ↦ hy.ne
  have hT : Measurable fun p : α × G ↦ p.2 + f p.1 := measurable_snd.add (hf.comp measurable_fst)
  -- The integral is the total mass of the law of η + f x. The pushforward preserves
  -- this mass, so we can compute it on the product as μ univ times the integral of ρ.
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← map_add_prod_withDensity μ hf hρ,
    map_apply hT .univ, Set.preimage_univ, ← Set.univ_prod_univ, prod_prod,
    withDensity_apply _ .univ, setLIntegral_univ]
  exact ENNReal.mul_lt_top (measure_lt_top μ _) hρ₁.lt_top

end Skew

end Measure

end MeasureTheory
