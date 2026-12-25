/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic

/-!
# Doubling of Muckenhoupt weights

This file proves that a Muckenhoupt `A_p` weight `w` for a doubling measure `μ` defines a doubling
measure `w dμ`.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.isDoubling_withDensity`: if `w ∈ A_p` with respect to a
  measure `μ` that is doubling with constant `D`, then `μ.withDensity w` is doubling with constant
  `D ^ p * [w]_{A_p}`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0} {p : ℝ}
  {w : X → ℝ≥0∞}

/-- **Weighted doubling for `A_p`.** If `μ` is doubling with constant `D` and `w ∈ A_p` with respect
to `μ`, then `μ.withDensity w` is doubling with constant `D ^ p * [w]_{A_p}`. -/
theorem IsMuckenhouptAp.isDoubling_withDensity (hw : μ.IsMuckenhouptAp p w)
    (hD : IsDoubling μ D) :
    IsDoubling (μ.withDensity w) (D ^ p * (μ.muckenhouptApConst p w).toNNReal) := by
  have hp : 0 < p := one_pos.trans hw.one_lt
  refine isDoubling_iff.2 fun x r ↦ ?_
  rcases eq_or_ne (μ (ball x (2 * r))) 0 with h0 | h0
  · simp [withDensity_absolutelyContinuous μ w h0]
  have hr : 0 < 2 * r := nonempty_ball.1 (nonempty_of_measure_ne_zero h0)
  have hratio : 1 ≤ (D : ℝ≥0∞) ^ p * (μ (ball x r) / μ (ball x (2 * r))) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_div_assoc]
    refine ENNReal.one_le_rpow ?_ hp
    rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl (hw.measure_ball_lt_top _ _).ne), one_mul]
    exact hD.measure_ball_two_mul_le x r
  have hle := hw.measure_div_rpow_le (ball_subset_ball (x := x) (by linarith : r ≤ 2 * r))
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg D hp.le, ENNReal.coe_toNNReal hw.const_lt_top.ne]
  calc (μ.withDensity w) (ball x (2 * r))
      ≤ (μ.withDensity w) (ball x (2 * r)) *
          ((D : ℝ≥0∞) ^ p * (μ (ball x r) / μ (ball x (2 * r))) ^ p) :=
        le_mul_of_one_le_right' hratio
    _ ≤ (μ.withDensity w) (ball x (2 * r)) * ((D : ℝ≥0∞) ^ p * (μ.muckenhouptApConst p w *
          ((μ.withDensity w) (ball x r) / (μ.withDensity w) (ball x (2 * r))))) := by gcongr
    _ = (D : ℝ≥0∞) ^ p * μ.muckenhouptApConst p w * ((μ.withDensity w) (ball x (2 * r)) *
          ((μ.withDensity w) (ball x r) / (μ.withDensity w) (ball x (2 * r)))) := by ring
    _ ≤ (D : ℝ≥0∞) ^ p * μ.muckenhouptApConst p w * (μ.withDensity w) (ball x r) := by
        gcongr
        exact ENNReal.mul_div_le

end MeasureTheory.Measure
