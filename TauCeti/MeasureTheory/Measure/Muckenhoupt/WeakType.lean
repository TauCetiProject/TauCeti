/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Integral.Average.Doubling

/-!
# Weak-type maximal inequalities for Muckenhoupt weights

This file proves the weighted weak-type `(p, p)` and `(1, 1)` maximal inequalities for
Muckenhoupt `A_p` and `A₁` weights with respect to the uncentred Hardy–Littlewood maximal
operator `M_u`, for a doubling measure.

## Main results

* `MeasureTheory.Measure.IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le`: for a
  doubling measure `μ` with constant `D` and `w ∈ A_p`, the weighted weak-type `(p, p)` bound for
  `M_u` with constant `D^(2p) [w]_{A_p}`.
* `MeasureTheory.Measure.IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le`: for a
  doubling measure `μ` with constant `D` and `w ∈ A₁`, the weighted weak-type `(1, 1)` bound for
  `M_u` with constant `D^2 [w]_{A₁}`.

## Proof

Both bounds follow the proof of the unweighted weak-type bound
`TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`, unified in a single helper for any positive
exponent `p` and finite constant `C`. The covering reduction
`TauCeti.mul_measure_lt_uncenteredMaximalFunction_le_lintegral`, applied to `ν = μ.withDensity w`,
leaves an estimate on each ball `B` on which the average of `‖f‖ₑ` exceeds `t`. There
`t ≤ D² ⨍⁻_{4B} 1_B ‖f‖ₑ` by `TauCeti.IsDoubling.setLAverage_ball_le_mul_setLAverage_indicator`
with `k = 2`, and the ball-average bound of the weight class
(`MeasureTheory.Measure.IsMuckenhouptAp.measure_mul_rpow_setLAverage_le`,
`MeasureTheory.Measure.IsMuckenhouptA1.measure_mul_setLAverage_le`) on `4B` controls `w(4B)`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm F] {μ : Measure X} {D : ℝ≥0} {p : ℝ} {w : X → ℝ≥0∞}

/-- Common weighted weak-type `(p, p)` reduction for any positive exponent `p` and any weight
satisfying a ball-average bound with finite constant `C`. -/
private theorem rpow_mul_withDensity_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ∞) (hμw : μ ≪ μ.withDensity w)
    (hball : ∀ (g : X → ℝ≥0∞) (x : X) (r : ℝ),
      (μ.withDensity w) (ball x r) * (⨍⁻ z in ball x r, g z ∂μ) ^ p ≤
        C * ∫⁻ z in ball x r, g z ^ p * w z ∂μ)
    (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ := by
  have hc : (D : ℝ≥0∞) ^ (2 * p) * C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)) hC
  rw [← lintegral_const_mul' _ _ hc]
  refine mul_measure_lt_uncenteredMaximalFunction_le_lintegral (τ := 4) (by norm_num)
    (fun _ _ h ↦ hμw h) f
    fun y r hr ht ↦ ?_
  rw [lintegral_const_mul' _ _ hc]
  have hle : t ≤ (D : ℝ≥0∞) ^ 2 * ⨍⁻ z in ball y (4 * r), (ball y r).indicator (‖f ·‖ₑ) z ∂μ := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      ht.le.trans (hD.setLAverage_ball_le_mul_setLAverage_indicator (‖f ·‖ₑ) y r 2)
  have hB := hball ((ball y r).indicator (‖f ·‖ₑ)) y (4 * r)
  have hrhs : ∫⁻ z in ball y (4 * r), ((ball y r).indicator (‖f ·‖ₑ) z) ^ p * w z ∂μ =
      ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by
    have hind : (fun z ↦ ((ball y r).indicator (‖f ·‖ₑ) z) ^ p * w z) =
        (ball y r).indicator (fun z ↦ ‖f z‖ₑ ^ p * w z) := by
      ext z; by_cases hz : z ∈ ball y r <;> simp [hz, ENNReal.zero_rpow_of_pos hp]
    rw [hind, setLIntegral_indicator measurableSet_ball,
      inter_eq_left.2 (ball_subset_ball (by linarith))]
  have hpow : t ^ p ≤ (D : ℝ≥0∞) ^ (2 * p) *
      (⨍⁻ z in ball y (4 * r), (ball y r).indicator (‖f ·‖ₑ) z ∂μ) ^ p := by
    rw [ENNReal.rpow_mul, ENNReal.rpow_two, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow hle hp.le
  calc t ^ p * (μ.withDensity w) (ball y (4 * r))
      ≤ ((D : ℝ≥0∞) ^ (2 * p) *
          (⨍⁻ z in ball y (4 * r), (ball y r).indicator (‖f ·‖ₑ) z ∂μ) ^ p) *
          (μ.withDensity w) (ball y (4 * r)) := by gcongr
    _ = (D : ℝ≥0∞) ^ (2 * p) * ((μ.withDensity w) (ball y (4 * r)) *
          (⨍⁻ z in ball y (4 * r), (ball y r).indicator (‖f ·‖ₑ) z ∂μ) ^ p) := by ring
    _ ≤ (D : ℝ≥0∞) ^ (2 * p) * (C * ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ) := by
        rw [hrhs] at hB; gcongr
    _ = (D : ℝ≥0∞) ^ (2 * p) * C * ∫⁻ z in ball y r, ‖f z‖ₑ ^ p * w z ∂μ := by ring

/-- **Weighted weak-type `(p, p)` inequality for `M_u` with `A_p` weights:** if `μ` is doubling
with constant `D` and `w ∈ A_p` (`1 < p`), then for every `f` and every `t : ℝ≥0∞`,
`t ^ p * w({M_u f > t}) ≤ D ^ (2 * p) * [w]_{A_p} * ∫ ‖f‖ₑ ^ p * w dμ`. -/
theorem IsMuckenhouptAp.rpow_mul_meas_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hw : μ.IsMuckenhouptAp p w) (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ (2 * p) * μ.muckenhouptApConst p w * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ :=
  rpow_mul_withDensity_lt_uncenteredMaximalFunction_le hD (one_pos.trans hw.one_lt)
    hw.const_lt_top.ne
    (withDensity_absolutelyContinuous' hw.aemeasurable (hw.ae_pos.mono fun _ hz ↦ hz.ne'))
    hw.measure_mul_rpow_setLAverage_le f t

/-- **Weighted weak-type `(1, 1)` inequality for `M_u` with `A₁` weights:** if `μ` is doubling
with constant `D` and `w ∈ A₁`, then for every `f` and every `t : ℝ≥0∞`,
`t * w({M_u f > t}) ≤ D ^ 2 * [w]_{A₁} * ∫ ‖f‖ₑ * w dμ`. -/
theorem IsMuckenhouptA1.mul_meas_lt_uncenteredMaximalFunction_le (hD : IsDoubling μ D)
    (hw : μ.IsMuckenhouptA1 w) (f : X → F) (t : ℝ≥0∞) :
    t * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
      (D : ℝ≥0∞) ^ 2 * μ.muckenhouptA1Const w * ∫⁻ x, ‖f x‖ₑ * w x ∂μ := by
  simpa only [ENNReal.rpow_one, mul_one, ENNReal.rpow_two] using
    rpow_mul_withDensity_lt_uncenteredMaximalFunction_le hD zero_lt_one hw.const_lt_top.ne
      (withDensity_absolutelyContinuous' hw.aemeasurable (hw.ae_pos.mono fun _ hz ↦ hz.ne'))
      (fun g x r ↦ by simpa only [ENNReal.rpow_one] using hw.measure_mul_setLAverage_le g x r) f t

end MeasureTheory.Measure
