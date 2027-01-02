/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The density of an infinite product measure on finitely many coordinates

Let `μ i` and `ν i` be probability measures. If `μ i` has density `f i` with respect to `ν i` for
every `i` in a finite set `I`, then on the events that depend only on the coordinates in `I` the
product of the `μ i` has density `x ↦ ∏ i ∈ I, f i (x i)` with respect to the product of the `ν i`.
This needs no absolute continuity of the whole products.

## Main results

* `TauCeti.MeasureTheory.Measure.infinitePi_apply_eq_setLIntegral_prod`.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace TauCeti.MeasureTheory.Measure

/-- **The density of a product measure on finitely many coordinates.** Let all `μ i` and all `ν i`
be probability measures. If `μ i` has density `f i` with respect to `ν i` for every `i` in a finite
set `I`, then on the events that depend only on the coordinates in `I` the product of the `μ i` has
density `x ↦ ∏ i ∈ I, f i (x i)` with respect to the product of the `ν i`. -/
theorem infinitePi_apply_eq_setLIntegral_prod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : ∀ i, X i → ℝ≥0∞} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) (ν i)) (hμ : ∀ i ∈ I, μ i = (ν i).withDensity (f i))
    {s : Set (∀ i, X i)} (hs : MeasurableSet[MeasurableSpace.pi.comap I.restrict] s) :
    infinitePi μ s = ∫⁻ x in s, ∏ i ∈ I, f i (x i) ∂infinitePi ν := by
  obtain ⟨t, ht, rfl⟩ := hs
  have hpi : Measure.pi (fun i : I ↦ μ i) =
      (Measure.pi fun i : I ↦ ν i).withDensity fun y ↦ ∏ i : I, f i (y i) := by
    have (i : I) : SigmaFinite ((ν i).withDensity (f i)) := hμ i i.property ▸ inferInstance
    rw [← pi_withDensity₀ _ fun i : I ↦ hf i i.property]
    exact congrArg Measure.pi (funext fun i ↦ hμ i i.property)
  have hprod : AEMeasurable (fun y : ∀ i : I, X i ↦ ∏ i : I, f i (y i))
      (Measure.pi fun i : I ↦ ν i) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦
      (hf i i.property).comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
  have hres (κ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (κ i)] :
      MeasurePreserving (I.restrict (π := X)) (infinitePi κ) (Measure.pi fun i : I ↦ κ i) :=
    ⟨Finset.measurable_restrict I, infinitePi_map_restrict κ⟩
  calc infinitePi μ (I.restrict ⁻¹' t)
      = Measure.pi (fun i : I ↦ μ i) t := (hres μ).measure_preimage ht.nullMeasurableSet
    _ = ∫⁻ y in t, ∏ i : I, f i (y i) ∂Measure.pi fun i : I ↦ ν i := by
      rw [hpi, withDensity_apply _ ht]
    _ = ∫⁻ x in I.restrict ⁻¹' t, ∏ i : I, f i (x i) ∂infinitePi ν :=
      (((hres ν).restrict_preimage ht).lintegral_comp' hprod.restrict).symm
    _ = ∫⁻ x in I.restrict ⁻¹' t, ∏ i ∈ I, f i (x i) ∂infinitePi ν :=
      lintegral_congr fun x ↦ Finset.prod_coe_sort I fun i ↦ f i (x i)

end TauCeti.MeasureTheory.Measure
