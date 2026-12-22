/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Clipped finite sums and their slopes

For a finite set `S` of indices and coefficients `f : ℕ → E`, the clipped sum
`TauCeti.clippedSum S f x = ∑ n ∈ S, min(1, x/n) • f n` is piecewise linear in `x`, changing
slope at each `x = n`. Its slope is the step function
`TauCeti.clippedSlope S f x = ∑ n ∈ S, 1_{x < n} n⁻¹ • f n`.

## Main results

* `TauCeti.clippedSum_sub_eq_integral`: the clipped sum is a primitive of its slope, across all
  knots and for either orientation of the interval.
* `TauCeti.smul_clippedSlope_eq`: multiplying the slope by `x` gives the clipped sum with the
  coefficients at indices `n ≤ x` set to zero. A pointwise estimate for clipped sums that is
  uniform in the coefficients therefore also bounds the slope.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The clipped sum `∑ n ∈ S, min(1, x/n) • f n`. -/
noncomputable def clippedSum (S : Finset ℕ) (f : ℕ → E) (x : ℝ) : E :=
  ∑ n ∈ S, min 1 (x / n) • f n

/-- The finite sum defining `clippedSum`. -/
theorem clippedSum_def (S : Finset ℕ) (f : ℕ → E) (x : ℝ) :
    clippedSum S f x = ∑ n ∈ S, min 1 (x / n) • f n :=
  (rfl)

/-- The slope of `clippedSum S f`: the step function `∑ n ∈ S, 1_{x < n} n⁻¹ • f n`. -/
noncomputable def clippedSlope (S : Finset ℕ) (f : ℕ → E) (x : ℝ) : E :=
  ∑ n ∈ S, (Iio (n : ℝ)).indicator (fun _ ↦ (n : ℝ)⁻¹ • f n) x

/-- The finite sum defining `clippedSlope`. -/
theorem clippedSlope_def (S : Finset ℕ) (f : ℕ → E) (x : ℝ) :
    clippedSlope S f x = ∑ n ∈ S, (Iio (n : ℝ)).indicator (fun _ ↦ (n : ℝ)⁻¹ • f n) x :=
  (rfl)

/-- The slope of a clipped sum is interval integrable, for any two endpoints. -/
theorem intervalIntegrable_clippedSlope (S : Finset ℕ) (f : ℕ → E) (a b : ℝ) :
    IntervalIntegrable (clippedSlope S f) volume a b := by
  have h : clippedSlope S f = ∑ n ∈ S, (Iio (n : ℝ)).indicator (fun _ ↦ (n : ℝ)⁻¹ • f n) := by
    ext x
    rw [clippedSlope_def, Finset.sum_apply]
  rw [h]
  exact IntervalIntegrable.sum S fun n _ ↦
    intervalIntegrable_indicator_const measurableSet_Iio.nullMeasurableSet _ a b

/-- A clipped sum is a primitive of its slope. The formula holds across all knots and for either
orientation of the interval. -/
theorem clippedSum_sub_eq_integral [CompleteSpace E] (S : Finset ℕ) (f : ℕ → E) (a b : ℝ) :
    clippedSum S f b - clippedSum S f a = ∫ x in a..b, clippedSlope S f x := by
  simp_rw [clippedSlope_def, clippedSum_def]
  rw [intervalIntegral.integral_finsetSum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.intervalIntegral.integral_indicator_Iio_const, smul_smul, ← sub_smul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hclip (x : ℝ) : min 1 (x / n) = min x n * (n : ℝ)⁻¹ := by
      conv_lhs => rw [← div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
      rw [min_div_div_right (Nat.cast_nonneg n), min_comm, div_eq_mul_inv]
    rw [hclip, hclip, ← sub_mul]
  · exact fun n _ ↦ intervalIntegrable_indicator_const measurableSet_Iio.nullMeasurableSet _ a b

/-- Multiplying the slope by the scale `x` gives the clipped sum with the coefficients at indices
`n ≤ x` set to zero. -/
theorem smul_clippedSlope_eq (S : Finset ℕ) (f : ℕ → E) (x : ℝ) :
    x • clippedSlope S f x = clippedSum S (fun n ↦ if x < (n : ℝ) then f n else 0) x := by
  rw [clippedSlope_def, clippedSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hx : x < (n : ℝ)
  · rw [ite_eq_left hx, indicator_of_mem (mem_Iio.mpr hx), smul_smul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [min_eq_right ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hx.le),
      div_eq_mul_inv]
  · rw [ite_eq_right hx, indicator_of_notMem (fun h ↦ hx (mem_Iio.mp h))]
    simp

end TauCeti
