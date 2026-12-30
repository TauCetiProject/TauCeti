/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Skew translations of a product measure

Assume measurable subtraction, a right-invariant s-finite measure `ν`, a `μ`-a.e. measurable
map `f` and a `ν`-a.e. measurable weight `ρ`. The skew translation `(x, z) ↦ (x, z + f x)`
carries `μ.prod (ν.withDensity ρ)` to `μ.prod ν` weighted by `ρ (y - f x)`.
For s-finite `μ`, the second marginal has density `y ↦ ∫ ρ (y - f x) dμ(x)` with respect to `ν`.
For the unweighted case see `measurePreserving_skew_add_right` in
`TauCeti.MeasureTheory.Group.Prod`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {G : Type*} [MeasurableSpace G] [AddGroup G]
  {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant]

/-- **The joint law of `(x, η + f x)`.** Assume measurable subtraction, `μ`-a.e. measurable `f`
and `ν`-a.e. measurable `ρ`. For a right-invariant s-finite measure `ν`, the skew
translation `(x, z) ↦ (x, z + f x)` carries `μ.prod (ν.withDensity ρ)` to `μ.prod ν` weighted by
the joint density `ρ (y - f x)`. -/
theorem map_skew_add_prod_withDensity [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    (μ.prod (ν.withDensity ρ)).map (fun p ↦ (p.1, p.2 + f p.1)) =
      (μ.prod ν).withDensity fun p ↦ ρ (p.2 - f p.1) := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  have hS : AEMeasurable (fun p : α × G ↦ (p.1, p.2 + f p.1)) (μ.prod (ν.withDensity ρ)) :=
    measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.add hf.comp_fst)
  ext s hs
  rw [map_apply_of_aemeasurable hS hs, prod_apply₀ (hS.nullMeasurable hs),
    withDensity_prod_apply ((hρ.aestronglyMeasurable.comp_prod_sub hf).aemeasurable) hs]
  refine lintegral_congr fun x ↦ ?_
  have h := congrArg (fun m : Measure G ↦ m (Prod.mk x ⁻¹' s))
    (map_add_right_withDensity ν ρ (f x))
  -- Both nested preimages select exactly those z with (x, z + f x) in s.
  simpa only [map_apply (measurable_add_const _) (measurable_prodMk_left hs),
    withDensity_apply _ (measurable_prodMk_left hs), ← Set.preimage_comp, Function.comp_def] using h

/-- **The law of `η + f x`.** Assume measurable subtraction, `μ`-a.e. measurable `f` and
`ν`-a.e. measurable `ρ`. For a right-invariant s-finite measure `ν` and an s-finite `μ`, the
image of `μ.prod (ν.withDensity ρ)` under `(x, z) ↦ z + f x` is `ν` weighted by
`y ↦ ∫ ρ (y - f x) dμ(x)`. For the commutative case with `f = id`, see
`MeasureTheory.conv_withDensity_eq_withDensity_lintegral`. -/
theorem map_add_prod_withDensity [MeasurableSub₂ G] (μ : Measure α)
    [SFinite μ] {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    (μ.prod (ν.withDensity ρ)).map (fun p ↦ p.2 + f p.1) =
      ν.withDensity fun y ↦ ∫⁻ x, ρ (y - f x) ∂μ := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  have hT : AEMeasurable (fun p : α × G ↦ p.2 + f p.1) (μ.prod (ν.withDensity ρ)) :=
    measurable_snd.aemeasurable.add hf.comp_fst
  have hh := (hρ.aestronglyMeasurable.comp_prod_sub hf).aemeasurable
  rw [← snd_map_prodMk₀ measurable_fst.aemeasurable hT, map_skew_add_prod_withDensity μ hf hρ]
  exact snd_withDensity_prod hh

end MeasureTheory.Measure
