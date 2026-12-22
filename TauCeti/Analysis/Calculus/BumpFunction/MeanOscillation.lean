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

/-- The bound of the mollification kernel, in the form of a bound for a weight. -/
private theorem ContDiffBump.norm_normed_sub_le (φ : ContDiffBump (0 : E)) {K : ℝ}
    (hK : φ.rOut ≤ K * φ.rIn) (x z : E) :
    ‖φ.normed μ (x - z)‖ ≤ (K ^ finrank ℝ E).toNNReal / μ.real (ball x φ.rOut) := by
  have hK0 : 0 < K := pos_of_mul_pos_left (φ.rOut_pos.trans_le hK) φ.rIn_pos.le
  rw [Real.coe_toNNReal _ (by positivity)]
  exact φ.norm_normed_sub_le_div_measureReal_ball μ hK x z

/-- **A mollification is close to the average.** Let `φ` be a smooth bump centred at `0` with
`φ.rOut ≤ K φ.rIn`, and `B` the ball of radius `φ.rOut` about `x`. The mollification of `u` at `x`
differs from the average of `u` over `B` by at most `K ^ n` times the mean oscillation of `u` on
`B`, where `n` is the dimension. No integrability of `u` is assumed: if `u` is measurable but not
integrable on `B`, the mean oscillation is infinite. -/
theorem ContDiffBump.enorm_normed_convolution_sub_setAverage_le (φ : ContDiffBump (0 : E)) {K : ℝ}
    (hK : φ.rOut ≤ K * φ.rIn) (u : E → F) (x : E) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ≤
      ENNReal.ofReal (K ^ finrank ℝ E) *
        ⨍⁻ y in ball x φ.rOut, ‖u y - ⨍ z in ball x φ.rOut, u z ∂μ‖ₑ ∂μ := by
  rw [convolution_lsmul_swap]
  exact TauCeti.enorm_integral_smul_sub_setAverage_le measurableSet_ball
    (fun _ ↦ φ.normed_sub_eq_zero_of_notMem_ball μ) (fun z _ ↦ φ.norm_normed_sub_le hK x z)
    (φ.integral_normed_sub μ x)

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
  rw [convolution_lsmul_swap, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  exact TauCeti.setLAverage_enorm_sub_integral_smul_le measurableSet_ball
    (fun _ ↦ φ.normed_sub_eq_zero_of_notMem_ball μ) (fun z _ ↦ φ.norm_normed_sub_le hK x z)
    (φ.integral_normed_sub μ x)
