/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.VariationMeasure
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Weighted perimeter of an interval

The perimeter of a nonempty bounded interval on the line is the sum of the weight density at
its two endpoints. The unweighted variation measure is the sum of their Dirac masses.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Real

variable {a b : ℝ}

private theorem interval_variation_finite (a b : ℝ) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ (⊤ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
        totalVariationOn volume U ((Ioo a b).indicator 1) ≠ ∞ :=
  fun _ _ hK ↦ ⟨⊤, hK, by
    rw [← perimeter_def]
    rcases lt_or_ge a b with hab | hba
    · rw [perimeter_Ioo hab]
      norm_num
    · rw [Ioo_eq_empty_of_le hba, perimeter_empty]
      exact ENNReal.zero_ne_top⟩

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
    (interval_variation_finite a b)
  intro U _
  rw [← perimeter_def, perimeter_eq_encard_essentialBoundary_inter
    measurableSet_Ioo.nullMeasurableSet, essentialBoundary_Ioo hab]
  have hm : MeasurableSet (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) :=
    measurable_subtypeVal U.isOpen.measurableSet
  simp only [ν, add_apply, Measure.dirac_apply' _ hm]
  by_cases ha : a ∈ (U : Set ℝ) <;> by_cases hb : b ∈ (U : Set ℝ) <;>
    simp [a', b', ha, hb, insert_inter_of_mem, insert_inter_of_notMem, hab.ne,
      singleton_inter_of_notMem, encard_pair]; norm_num

/-- The weighted perimeter of a nonempty bounded open interval is the sum of its endpoint
densities. -/
theorem weightedPerimeter_Ioo {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hab : a < b) :
    weightedPerimeter W ⊤ (Ioo a b) =
      ENNReal.ofReal (Real.exp (-W a)) + ENNReal.ofReal (Real.exp (-W b)) := by
  rw [weightedPerimeter_def, weightedVariation_eq_lintegral_variationMeasure
    (u := (Ioo a b).indicator (1 : ℝ → ℝ)) hW
    (locallyIntegrableOn_indicator_const measurableSet_Ioo.nullMeasurableSet 1)
    (interval_variation_finite a b), variationMeasure_indicator_Ioo hab, lintegral_add_measure]
  simp

end TauCeti.Real
