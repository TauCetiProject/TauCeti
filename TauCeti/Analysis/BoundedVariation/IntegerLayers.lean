/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Discrete coarea for signed integer heights

For an integer-valued scalar weight, the real superlevel sets in the coarea formula are
constant on each integer unit interval. The variation measure and total variation are the
sums of the perimeter measures and perimeters of the integer layers.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

private theorem floor_eq_of_mem_Ico_intCast {n : ℤ} {t : ℝ} (ht : t ∈ Ico (n : ℝ) (n + 1)) :
    ⌊t⌋ = n :=
  le_antisymm (Int.floor_le_iff.mpr ht.2) (Int.le_floor.mpr ht.1)

private theorem lintegral_eq_tsum_intCast_of_constant_on_Ico {f : ℝ → ℝ≥0∞}
    (hf : ∀ (n : ℤ) (t : ℝ), t ∈ Ico (n : ℝ) (n + 1) → f t = f n) :
    ∫⁻ t, f t = ∑' n : ℤ, f n := by
  have hd : Pairwise (fun i j : ℤ ↦
      Disjoint (Ico (i : ℝ) (i + 1)) (Ico (j : ℝ) (j + 1))) := by
    intro i j hij
    exact disjoint_left.2 fun t hti htj ↦
      hij ((floor_eq_of_mem_Ico_intCast hti).symm.trans (floor_eq_of_mem_Ico_intCast htj))
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hf n t ht),
    setLIntegral_const, Real.volume_Ico]
  simp

private theorem setOf_lt_intCast_eq_of_mem_Ico {E : Type*} (m : E → ℤ)
    {t : ℝ} {n : ℤ} (ht : t ∈ Ico (n : ℝ) (n + 1)) :
    {x | t < (m x : ℝ)} = {x | n < m x} := by
  ext x
  change t < (m x : ℝ) ↔ n < m x
  rw [← Int.floor_lt, floor_eq_of_mem_Ico_intCast ht]

private theorem lintegral_apply_intSuperlevel_eq_tsum {E : Type*} (m : E → ℤ)
    (F : Set E → ℝ≥0∞) :
    ∫⁻ t, F {x | t < (m x : ℝ)} = ∑' n : ℤ, F {x | n < m x} := by
  calc
    _ = ∑' n : ℤ, F {x | (n : ℝ) < (m x : ℝ)} :=
      lintegral_eq_tsum_intCast_of_constant_on_Ico fun n t ht ↦ by
        rw [setOf_lt_intCast_eq_of_mem_Ico m ht]
        simp only [Int.cast_lt]
    _ = _ := tsum_congr fun n ↦ by simp only [Int.cast_lt]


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
the perimeter measures of its integer layers. -/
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

/-- The variation measure is the sum of the perimeter measures of the integer layers. -/
theorem variationMeasure_intCast_eq_sum
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ (m x : ℝ)) ≠ ∞) :
    variationMeasure μ Ω (fun x ↦ (m x : ℝ)) =
      Measure.sum fun n : ℤ ↦ variationMeasure μ Ω ({x | n < m x}.indicator 1) := by
  ext s hs
  rw [Measure.sum_apply _ hs, variationMeasure_intCast_apply_eq_tsum hm hfin hs]


end TauCeti
