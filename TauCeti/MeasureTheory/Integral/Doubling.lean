/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integrating tails normalized by the measure of a ball

On a space with doubling measure, the natural volume factor in a singular kernel is
`V(x,y) = μ(B(x, dist x y))`. There need not be a single power of the distance comparable to
this volume. On a dyadic annulus about `y`, two doublings suffice to bound the measure of
the enclosing ball by `D² V(x,y)`. Thus decay of `f(x) V(x,y)` by any positive power gives a
uniform tail estimate, as needed for Hörmander's condition.

The annuli are as in `TauCeti.setLIntegral_ofReal_dist_rpow_neg_mul_le`. We use
`TauCeti.setLIntegral_le_tsum_of_ae_exists_mul_measure_le` to avoid any measurability or
finiteness assumptions on balls.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- If `f(x) μ(B(x, dist x y)) ≤ C (r / dist x y)^δ` outside the open ball of radius `2r`
about `y`, then the integral there is at most `D² C / (2^δ - 1)`. This includes the boundary
sphere, which can have positive measure even for a doubling measure. -/
theorem setLIntegral_compl_ball_le_of_mul_measure_ball_le (hD : IsDoubling μ D)
    {y : X} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {C : ℝ≥0∞} {f : X → ℝ≥0∞}
    (hf : ∀ x, 2 * r ≤ dist x y →
      f x * μ (ball x (dist x y)) ≤ C * ENNReal.ofReal ((r / dist x y) ^ δ)) :
    ∫⁻ x in {x | 2 * r ≤ dist x y}, f x ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  let q : ℝ := 2 ^ (-δ)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hsum : (∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1))) = ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
    have hratio : 1 / (2 ^ δ - 1) = q * (1 - q)⁻¹ := by
      have h₂ : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow one_lt_two hδ
      unfold q
      rw [Real.rpow_neg zero_le_two]
      field_simp
    simp_rw [ENNReal.ofReal_pow hq₀]
    rw [ENNReal.tsum_geometric_add_one, hratio, ENNReal.ofReal_mul hq₀,
      ENNReal.ofReal_inv_of_pos (sub_pos.2 hq), ENNReal.ofReal_sub _ hq₀, ENNReal.ofReal_one]
  rw [← hsum, ← ENNReal.tsum_mul_left]
  refine setLIntegral_le_tsum_of_ae_exists_mul_measure_le
    (S := fun k : ℕ ↦ ball y (2 ^ (k + 1) * (2 * r))) (.of_forall fun x hx ↦ ?_)
  have hr' := mul_pos two_pos hr
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hr').2 hx) one_lt_two
  refine ⟨k, mem_ball.2 ((div_lt_iff₀ hr').1 hk'), ?_⟩
  have hlow : 2 ^ (k + 1) * r ≤ dist x y := by
    rw [pow_succ, mul_assoc]
    exact (le_div_iff₀ hr').1 hk
  have hvol : μ (ball y (2 ^ (k + 1) * (2 * r))) ≤
      (D : ℝ≥0∞) ^ 2 * μ (ball x (dist x y)) := by
    refine (measure_mono (ball_subset_ball' ?_)).trans (hD.measure_ball_two_pow_mul_le x _ 2)
    nlinarith [dist_comm x y, dist_nonneg (x := x) (y := y)]
  have hdecay : (r / dist x y) ^ δ ≤ q ^ (k + 1) := by
    unfold q
    rw [Real.rpow_neg zero_le_two, inv_pow, Real.rpow_pow_comm zero_le_two,
      ← Real.inv_rpow (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (hr'.trans_le hx)).2
      ((le_inv_mul_iff₀ (by positivity)).2 hlow)) hδ.le
  calc
    _ ≤ f x * ((D : ℝ≥0∞) ^ 2 * μ (ball x (dist x y))) := by gcongr
    _ ≤ (D : ℝ≥0∞) ^ 2 * (C * ENNReal.ofReal ((r / dist x y) ^ δ)) := by
      rw [mul_left_comm]
      gcongr _ * ?_
      exact hf x hx
    _ ≤ _ := by rw [mul_assoc]; gcongr

end TauCeti.IsDoubling
