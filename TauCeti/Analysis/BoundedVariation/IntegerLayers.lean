/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
public import TauCeti.MeasureTheory.Measure.IntegerSlabs

/-!
# Discrete coarea for signed integer heights

For an integer-valued scalar weight, the real superlevel sets in the coarea formula are
constant on each integer unit interval. The variation measure and total variation are the
sums of the perimeter measures and perimeters of the integer superlevel sets `{x | n < m x}`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {m : E → ℤ}

/-- The total variation of a signed integer height is the sum of the perimeters of its
integer superlevel sets. The identity also holds for infinite variation. -/
theorem totalVariationOn_intCast_eq_tsum_perimeter
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω μ) :
    totalVariationOn μ Ω (fun x ↦ (m x : ℝ)) =
      ∑' n : ℤ, perimeter μ Ω {x | n < m x} := by
  rw [totalVariationOn_eq_lintegral_perimeter hm]
  exact lintegral_apply_intSuperlevel_eq_tsum m (perimeter μ Ω)

/-- On every Borel test set the variation measure of a signed integer height is the sum of
the perimeter measures of its integer superlevel sets `{x | n < m x}`. -/
theorem variationMeasure_intCast_apply_eq_tsum
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ (m x : ℝ)) ≠ ∞)
    {s : Set Ω} (hs : MeasurableSet s) :
    variationMeasure μ Ω (fun x ↦ (m x : ℝ)) s =
      ∑' n : ℤ, variationMeasure μ Ω ({x | n < m x}.indicator 1) s := by
  rw [variationMeasure_apply_eq_lintegral hm hfin hs]
  exact lintegral_apply_intSuperlevel_eq_tsum m
    (fun B ↦ variationMeasure μ Ω (B.indicator 1) s)

/-- The variation measure is the sum of the perimeter measures of the integer superlevel
sets `{x | n < m x}`. -/
theorem variationMeasure_intCast_eq_sum
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ (m x : ℝ)) ≠ ∞) :
    variationMeasure μ Ω (fun x ↦ (m x : ℝ)) =
      Measure.sum fun n : ℤ ↦ variationMeasure μ Ω ({x | n < m x}.indicator 1) := by
  ext s hs
  rw [Measure.sum_apply _ hs, variationMeasure_intCast_apply_eq_tsum hm hfin hs]


end TauCeti
