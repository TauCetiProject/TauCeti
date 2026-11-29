/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Variation measure of an interval

The variation measure of the indicator of a nonempty bounded open interval is the sum of the
two endpoint Dirac measures.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Real

variable {a b : ℝ}

/-- The unweighted variation measure of the indicator of an interval has a unit atom at each
endpoint. -/
theorem variationMeasure_indicator_Ioo (hab : a < b) :
    variationMeasure volume (⊤ : Opens ℝ) ((Ioo a b).indicator 1) =
      Measure.dirac (⟨a, mem_univ a⟩ : (⊤ : Opens ℝ)) +
        Measure.dirac (⟨b, mem_univ b⟩ : (⊤ : Opens ℝ)) := by
  let a' : (⊤ : Opens ℝ) := ⟨a, mem_univ a⟩
  let b' : (⊤ : Opens ℝ) := ⟨b, mem_univ b⟩
  let ν := Measure.dirac a' + Measure.dirac b'
  have : IsFiniteMeasure ν :=
    inferInstanceAs (IsFiniteMeasure (Measure.dirac a' + Measure.dirac b'))
  have : ν.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite ν
  symm
  apply eq_variationMeasure (ν := ν) (u := (Ioo a b).indicator (1 : ℝ → ℝ))
    (locallyIntegrableOn_indicator_const measurableSet_Ioo.nullMeasurableSet 1)
    (fun _ hK _ ↦ (convex_Ioo a b).exists_opens_totalVariationOn_indicator_ne_top hK.isBounded)
  intro U _
  rw [← perimeter_def, perimeter_eq_encard_essentialBoundary_inter
    measurableSet_Ioo.nullMeasurableSet, essentialBoundary_Ioo hab]
  have hm : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) :=
    measurable_subtypeVal U.isOpen.measurableSet
  simp only [ν, add_apply, Measure.dirac_apply' _ hm]
  by_cases ha : a ∈ (U : Set ℝ) <;> by_cases hb : b ∈ (U : Set ℝ) <;>
    simp [a', b', ha, hb, insert_inter_of_mem, insert_inter_of_notMem, hab.ne,
      singleton_inter_of_notMem, encard_pair]; norm_num

end TauCeti.Real
