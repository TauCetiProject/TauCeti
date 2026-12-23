/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integrals of powers of the absolute value over discs

The integral of `|w| ^ n` over the disc of radius `r` about the origin of `ℂ`, evaluated from the
formula for a power of the norm on a finite-dimensional real normed space
(`TauCeti.setLIntegral_closedBall_enorm_sub_rpow`).

## Main results

* `TauCeti.Complex.setLIntegral_ball_enorm_pow`: the integral is `2 * π * r ^ (n + 2) / (n + 2)`.
-/

public section

open MeasureTheory Metric

namespace TauCeti.Complex

/-- The integral of `|w| ^ n` over the disc of radius `r` about the origin is
`2 * π * r ^ (n + 2) / (n + 2)`. -/
theorem setLIntegral_ball_enorm_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ w in ball (0 : ℂ) r, ‖w‖ₑ ^ n =
      ENNReal.ofReal (2 * Real.pi * r ^ (n + 2) / (n + 2)) := by
  have hn : -(Module.finrank ℝ ℂ : ℝ) < n := by
    rw [Complex.finrank_real_complex]
    exact (neg_lt_zero.2 (by norm_num)).trans_le n.cast_nonneg
  have h := setLIntegral_closedBall_enorm_sub_rpow (mu := (volume : Measure ℂ)) hn hr 0
  simp only [zero_sub, eNorm_neg, ENNReal.rpow_natCast, Complex.finrank_real_complex] at h
  have hpow : r ^ (((2 : ℕ) : ℝ) + n) = r ^ (n + 2) := by
    rw [← Nat.cast_add, Real.rpow_natCast, add_comm]
  rw [← Measure.restrict_closedBall_eq_restrict_ball, h, hpow,
    Complex.volume_real_ball 0 zero_le_one]
  congr 1
  push_cast
  ring

end TauCeti.Complex
