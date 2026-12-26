/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Skew translations of a product measure

On an additive group `G` with a right-invariant s-finite measure `ν`, a measurable map
`f : α → G` gives the skew translation `(x, z) ↦ (x, z + f x)` of `α × G`. It carries
`μ.prod (ν.withDensity ρ)`, the law of a pair `(x, η)` with `η` independent of `x` and of density
`ρ`, to `μ.prod ν` weighted by the joint density `ρ (y - f x)`. Its second marginal, the law of
`η + f x`, has density `y ↦ ∫ ρ (y - f x) dμ(x)` for an s-finite `μ`; this density is finite for
almost every `y` when `μ` is finite and `ρ` has finite integral.

## Main results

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

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {G : Type*} [MeasurableSpace G] [AddGroup G]
  {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant]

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
  have hh := hρ.comp_sub_comp_fst μ hf
  rw [← snd_map_prodMk measurable_fst hT, map_skew_add_prod_withDensity μ hf hρ]
  -- The second marginal of the joint density: integrate out `x` by Tonelli.
  ext s hs
  rw [snd_apply hs, withDensity_prod_apply hh (measurable_snd hs), withDensity_apply _ hs]
  have hhs := hh.restrict (s := Set.univ ×ˢ s)
  rw [← prod_restrict, restrict_univ] at hhs
  exact lintegral_lintegral_swap (f := fun x y ↦ ρ (y - f x)) hhs

/-- **The law of `η + f x` has a finite density almost everywhere.** If `μ` is finite and `ρ` has
finite integral, then `y ↦ ∫ ρ (y - f x) dμ(x)` is finite for `ν`-almost every `y`: its integral
is `μ univ * ∫ ρ dν`. -/
theorem ae_lintegral_sub_ne_top [MeasurableAdd₂ G] [MeasurableSub₂ G] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : Measurable f) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) : ∀ᵐ y ∂ν, ∫⁻ x, ρ (y - f x) ∂μ ≠ ∞ := by
  refine (ae_lt_top' (hρ.comp_sub_comp_fst μ hf).lintegral_prod_left' (ne_of_lt ?_)).mono
    fun y hy ↦ hy.ne
  -- By Tonelli and the right invariance of `ν`, the integral is `∫ ρ dν * μ univ`.
  rw [← lintegral_lintegral_swap (f := fun x y ↦ ρ (y - f x)) (hρ.comp_sub_comp_fst μ hf)]
  simp_rw [lintegral_sub_right_eq_self (μ := ν) ρ, lintegral_const]
  exact ENNReal.mul_lt_top hρ₁.lt_top (measure_lt_top μ _)

end MeasureTheory.Measure
