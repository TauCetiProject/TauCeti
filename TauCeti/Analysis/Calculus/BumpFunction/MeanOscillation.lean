/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InfEDist

/-!
# Mollifications and averages over balls

The mollification at `x` of a function `u` by a smooth bump `φ` centred at `0` is a weighted average
of `u` over the ball `B` of radius `φ.rOut` about `x`. If `φ.rOut ≤ K φ.rIn`, the weight is at most
`K ^ n` times the uniform one, where `n` is the dimension, so the mollification differs from the
average of `u` over `B` by at most `K ^ n` times the mean oscillation of `u` on `B`
(`ContDiffBump.enorm_normed_convolution_sub_setAverage_le`), and the mean over `B` of the distance
from `u` to the mollification is at most `1 + K ^ n` times that mean oscillation
(`ContDiffBump.setLAverage_enorm_sub_normed_convolution_le`).
-/

public section

open ContinuousLinearMap Function MeasureTheory Metric Module
open scoped Convolution ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A mollification is close to the average.** Let `φ` be a smooth bump centred at `0` with
`φ.rOut ≤ K φ.rIn`, and `B` the ball of radius `φ.rOut` about `x`. The mollification of `u` at `x`
differs from the average of `u` over `B` by at most `K ^ n` times the mean oscillation of `u` on
`B`, where `n` is the dimension. No integrability of `u` is assumed: if `u` is not integrable on
`B`, both the average and the mollification are `0` by convention. -/
theorem ContDiffBump.enorm_normed_convolution_sub_setAverage_le (φ : ContDiffBump (0 : E)) {K : ℝ}
    (hK : φ.rOut ≤ K * φ.rIn) (u : E → F) (x : E) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ≤
      ENNReal.ofReal (K ^ finrank ℝ E) *
        ⨍⁻ y in ball x φ.rOut, ‖u y - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ∂μ := by
  have hK0 : 0 < K := pos_of_mul_pos_left (φ.rOut_pos.trans_le hK) φ.rIn_pos.le
  have hball : μ.real (ball x φ.rOut) = μ.real (closedBall (0 : E) φ.rOut) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos μ x φ.rOut_pos,
      Measure.addHaar_closedBall μ 0 φ.rOut_pos.le]
  rw [convolution_lsmul_swap]
  refine TauCeti.enorm_integral_smul_sub_setAverage_le (ρ := fun z ↦ φ.normed μ (x - z))
    (c := (K ^ finrank ℝ E).toNNReal) measurableSet_ball (fun z hz ↦ ?_) (fun z _ ↦ ?_) ?_
  · rw [← notMem_support, φ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    exact hz
  · rw [Real.norm_of_nonneg (φ.nonneg_normed _), hball, Real.coe_toNNReal _ (by positivity)]
    exact φ.normed_le_div_measure_closedBall_rOut μ K hK _
  · rw [integral_sub_left_eq_self (φ.normed μ) μ x, φ.integral_normed]

/-- **Oscillation about the mollification.** Let `φ` be a smooth bump centred at `0` with
`φ.rOut ≤ K φ.rIn`, and `B` the ball of radius `φ.rOut` about `x`. The mean over `B` of the distance
from `u` to its mollification at `x` is at most `1 + K ^ n` times the mean oscillation of `u` on
`B`, where `n` is the dimension. -/
theorem ContDiffBump.setLAverage_enorm_sub_normed_convolution_le (φ : ContDiffBump (0 : E)) {K : ℝ}
    (hK : φ.rOut ≤ K * φ.rIn) (u : E → F) (x : E) :
    ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤
      ENNReal.ofReal (1 + K ^ finrank ℝ E) *
        ⨍⁻ y in ball x φ.rOut, ‖u y - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ∂μ := by
  have hK0 : 0 < K := pos_of_mul_pos_left (φ.rOut_pos.trans_le hK) φ.rIn_pos.le
  set c := ⨍ z in ball x φ.rOut, u z ∂μ
  set M := ⨍⁻ y in ball x φ.rOut, ‖u y - c‖ₑ ∂μ
  set v := (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x
  calc ⨍⁻ y in ball x φ.rOut, ‖u y - v‖ₑ ∂μ
      ≤ ⨍⁻ y in ball x φ.rOut, (‖u y - c‖ₑ + ‖v - c‖ₑ) ∂μ := by
        refine laverage_mono_ae (.of_forall fun y ↦ ?_)
        simp only [← eDist_eq_eNorm_sub]
        exact edist_triangle_right _ _ _
    _ = M + ‖v - c‖ₑ := TauCeti.setLAverage_add_const (measure_ball_pos μ x φ.rOut_pos).ne'
        measure_ball_lt_top.ne _ _
    _ ≤ M + ENNReal.ofReal (K ^ finrank ℝ E) * M := by
        gcongr
        exact φ.enorm_normed_convolution_sub_setAverage_le hK u x
    _ = ENNReal.ofReal (1 + K ^ finrank ℝ E) * M := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
