/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measures on relatively open subsets of model ranges

On a relatively open subset `I.symm ⁻¹' U ∩ Set.range I` of the range of a
`ModelWithCorners 𝕜 E H`, two continuous nonnegative real densities presenting the same weighted
`[SigmaFinite ν] [ν.IsOpenPosMeasure]` measure agree pointwise there
(`ModelWithCorners.eqOn_of_withDensity_ofReal_eq`).

## Main results

* `ModelWithCorners.eqOn_of_withDensity_ofReal_eq`: continuous nonnegative real weights presenting
  the same weighted measure on a relatively open subset of `Set.range I` relative to a σ-finite
  reference measure positive on every nonempty open set agree pointwise there.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ModelWithCorners

/-- Continuous nonnegative real weights presenting the same weighted measure on a relatively open
subset of `range I` relative to a σ-finite reference measure `ν` positive on every nonempty open
set agree pointwise there. -/
theorem eqOn_of_withDensity_ofReal_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    [ν.IsOpenPosMeasure] {U : Set H} (hU : IsOpen U) {w₁ w₂ : E → ℝ}
    (hw₁ : ContinuousOn w₁ (I.symm ⁻¹' U ∩ range I))
    (hw₂ : ContinuousOn w₂ (I.symm ⁻¹' U ∩ range I))
    (h1 : ∀ y ∈ I.symm ⁻¹' U ∩ range I, 0 ≤ w₁ y)
    (h2 : ∀ y ∈ I.symm ⁻¹' U ∩ range I, 0 ≤ w₂ y)
    (heq : (ν.restrict (I.symm ⁻¹' U ∩ range I)).withDensity (fun y ↦ ENNReal.ofReal (w₁ y)) =
      (ν.restrict (I.symm ⁻¹' U ∩ range I)).withDensity (fun y ↦ ENNReal.ofReal (w₂ y))) :
    EqOn w₁ w₂ (I.symm ⁻¹' U ∩ range I) := by
  set V : Set E := I.symm ⁻¹' U ∩ range I
  have hVo : IsOpen (I.symm ⁻¹' U) := hU.preimage I.continuous_symm
  have hV : MeasurableSet V := hVo.measurableSet.inter I.isClosed_range.measurableSet
  have hae_enn : (fun y ↦ ENNReal.ofReal (w₁ y)) =ᵐ[ν.restrict V] fun y ↦ ENNReal.ofReal (w₂ y) :=
    (withDensity_eq_iff_of_sigmaFinite
      ((ENNReal.continuous_ofReal.comp_continuousOn hw₁).aemeasurable hV)
      ((ENNReal.continuous_ofReal.comp_continuousOn hw₂).aemeasurable hV)).1 heq
  have hae : w₁ =ᵐ[ν.restrict V] w₂ := by
    filter_upwards [ae_restrict_mem hV, hae_enn] with y hy hye
    exact (ENNReal.ofReal_eq_ofReal_iff (h1 y hy) (h2 y hy)).1 hye
  have hV_cl : V ⊆ closure (interior V) := by
    rw [interior_inter, hVo.interior_eq]
    exact (inter_subset_inter_right _ I.range_subset_closure_interior).trans hVo.inter_closure
  exact ν.eqOn_of_ae_eq hae hw₁ hw₂ hV_cl

end ModelWithCorners
