/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Skew translations of a product measure

On an additive group `G` with a right-invariant s-finite measure `ν`, an a.e. measurable
map `f : α → G` gives the skew translation `(x, z) ↦ (x, z + f x)` of `α × G`. It carries
`μ.prod (ν.withDensity ρ)` to `μ.prod ν` weighted by the joint density `ρ (y - f x)`.
For probability factors this models independent inputs. For the unweighted case see
`measurePreserving_skew_add_right` in `TauCeti.MeasureTheory.Group.Prod`.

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
/-- For a right-invariant s-finite measure `ν` and a.e. measurable `f`, the map `(x, y) ↦ y - f x`
is quasi-measure-preserving from `μ.prod ν` to `ν`: each of its sections is a translation. -/
theorem quasiMeasurePreserving_sub_comp_fst [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : AEMeasurable f μ) :
    QuasiMeasurePreserving (fun p : α × G ↦ p.2 - f p.1) (μ.prod ν) ν := by
  have hq : AEMeasurable (fun p : α × G ↦ p.2 - f p.1) (μ.prod ν) :=
    measurable_snd.aemeasurable.sub hf.comp_fst
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  exact QuasiMeasurePreserving.prod_of_right hq
    (ae_of_all _ fun x ↦ (measurePreserving_sub_right ν (f x)).quasiMeasurePreserving)

/-- An almost everywhere measurable `ρ` on `G` gives an almost everywhere measurable joint function
`(x, y) ↦ ρ (y - f x)` for `μ.prod ν`. -/
theorem _root_.AEMeasurable.comp_sub_comp_fst [MeasurableSub₂ G] (μ : Measure α)
    {β : Type*} [MeasurableSpace β]
    {ρ : G → β} (hρ : AEMeasurable ρ ν) {f : α → G} (hf : AEMeasurable f μ) :
    AEMeasurable (fun p : α × G ↦ ρ (p.2 - f p.1)) (μ.prod ν) :=
  hρ.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_comp_fst ν μ hf)

/-- **The joint law of `(x, η + f x)`.** For a right-invariant s-finite measure `ν`, the skew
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
    withDensity_prod_apply (hρ.comp_sub_comp_fst μ hf) hs]
  refine lintegral_congr fun x ↦ ?_
  have h := congrArg (fun m : Measure G ↦ m (Prod.mk x ⁻¹' s))
    (map_add_right_withDensity ν ρ (f x))
  -- Both nested preimages select exactly those z with (x, z + f x) in s.
  simpa only [map_apply (measurable_add_const _) (measurable_prodMk_left hs),
    withDensity_apply _ (measurable_prodMk_left hs)] using! h

/-- **The law of `η + f x`.** For a right-invariant s-finite measure `ν` and an s-finite `μ`, the
image of `μ.prod (ν.withDensity ρ)` under `(x, z) ↦ z + f x` is `ν` weighted by
`y ↦ ∫ ρ (y - f x) dμ(x)`. -/
theorem map_add_prod_withDensity [MeasurableSub₂ G] (μ : Measure α)
    [SFinite μ] {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν) :
    (μ.prod (ν.withDensity ρ)).map (fun p ↦ p.2 + f p.1) =
      ν.withDensity fun y ↦ ∫⁻ x, ρ (y - f x) ∂μ := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  have hT : AEMeasurable (fun p : α × G ↦ p.2 + f p.1) (μ.prod (ν.withDensity ρ)) :=
    measurable_snd.aemeasurable.add hf.comp_fst
  have hh := hρ.comp_sub_comp_fst μ hf
  rw [← snd_map_prodMk₀ measurable_fst.aemeasurable hT, map_skew_add_prod_withDensity μ hf hρ]
  exact snd_withDensity_prod hh

/-- **The law of `η + f x` has a finite density almost everywhere.** If `μ` is finite and `ρ` has
finite integral, then `y ↦ ∫ ρ (y - f x) dμ(x)` is finite for `ν`-almost every `y`: its integral
is `μ univ * ∫ ρ dν`. -/
theorem ae_lintegral_sub_ne_top [MeasurableSub₂ G] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) : ∀ᵐ y ∂ν, ∫⁻ x, ρ (y - f x) ∂μ ≠ ∞ := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  refine (ae_lt_top' (hρ.comp_sub_comp_fst μ hf).lintegral_prod_left' (ne_of_lt ?_)).mono
    fun y hy ↦ hy.ne
  have : MeasurableNeg G := ⟨by simpa using measurable_const_sub (0 : G)⟩
  rw [TauCeti.lintegral_lintegral_sub_right hρ hf]
  exact ENNReal.mul_lt_top (measure_lt_top μ _) hρ₁.lt_top

end MeasureTheory.Measure
