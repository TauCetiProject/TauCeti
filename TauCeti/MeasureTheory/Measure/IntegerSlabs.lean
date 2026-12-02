/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Measures of integer slabs

The measure of a null-measurable set is the sum of its measures in the integer slabs of
a measurable real-valued function (`TauCeti.measure_eq_tsum_inter_preimage_Ico`).
A function constant on each integer unit interval has Lebesgue integral equal to the sum
of its values at the integers (`TauCeti.lintegral_eq_tsum_intCast_of_constant_on_Ico`).
For any set function, this gives a sum over integer superlevel sets
(`TauCeti.lintegral_apply_intSuperlevel_eq_tsum`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The measure of `T` is the sum of the measures of its slices `m ≤ f x < m + 1`, for
`m ∈ ℤ`. -/
theorem measure_eq_tsum_inter_preimage_Ico {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {T : Set α} (hT : NullMeasurableSet T μ) :
    μ T = ∑' m : ℤ, μ (T ∩ f ⁻¹' Ico (m : ℝ) (m + 1)) := by
  rw [← measure_iUnion₀, ← inter_iUnion, ← preimage_iUnion, iUnion_Ico_intCast ℝ, preimage_univ,
    inter_univ]
  · exact fun m m' h ↦ ((pairwise_disjoint_Ico_intCast ℝ h).preimage f).aedisjoint.mono
      inter_subset_right inter_subset_right
  · exact fun m ↦ hT.inter ((hf measurableSet_Ico).nullMeasurableSet)

/-- A function constant on each integer unit interval has Lebesgue integral equal to the
sum of its values at the integers. No measurability assumption is needed. -/
theorem lintegral_eq_tsum_intCast_of_constant_on_Ico {f : ℝ → ℝ≥0∞}
    (hf : ∀ (n : ℤ) (t : ℝ), t ∈ Ico (n : ℝ) (n + 1) → f t = f n) :
    ∫⁻ t, f t = ∑' n : ℤ, f n := by
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ)]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hf n t ht),
    setLIntegral_const, Real.volume_Ico]
  simp

/-- For an integer-valued height and any set function, the Lebesgue integral over real
superlevel sets equals the sum over integer superlevel sets `{x | n < m x}`. -/
theorem lintegral_apply_intSuperlevel_eq_tsum {E : Type*} (m : E → ℤ)
    (F : Set E → ℝ≥0∞) :
    ∫⁻ t, F {x | t < (m x : ℝ)} = ∑' n : ℤ, F {x | n < m x} := by
  calc
    _ = ∑' n : ℤ, F {x | (n : ℝ) < (m x : ℝ)} :=
      lintegral_eq_tsum_intCast_of_constant_on_Ico fun n t ht ↦ by
        have hsets : {x | t < (m x : ℝ)} = {x | n < m x} := by
          ext x
          simp only [mem_ofPred_eq, ← Int.floor_lt, Int.floor_eq_on_Ico n t ht]
        rw [hsets]
        simp only [Int.cast_lt]
    _ = _ := tsum_congr fun n ↦ by simp only [Int.cast_lt]

end TauCeti
