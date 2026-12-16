/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrals of weighted trigonometric squares

The integrals of the squared sine and cosine on `[0, π]` are both `π / 2`.
Their weighted difference gives an integral comparison used in second-variation estimates.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral of a weighted difference of squared cosine and sine over `[0, π]`. -/
theorem integral_const_mul_cos_sq_sub_const_mul_sin_sq_zero_pi (A B : ℝ) :
    (∫ t in 0..Real.pi, A * Real.cos t ^ 2 - B * Real.sin t ^ 2) =
      (A - B) * Real.pi / 2 := by
  have hc : Continuous (fun t : ℝ ↦ A * Real.cos t ^ 2) := by fun_prop
  have hs : Continuous (fun t : ℝ ↦ B * Real.sin t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq]
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, mul_zero,
    zero_mul, sub_zero, zero_add]
  ring

/-- If the weighted difference of squared cosine and sine has nonnegative integral on
`[0, π]`, a lower bound for the sine-square coefficient is at most the cosine-square
coefficient. -/
theorem le_of_integral_const_mul_cos_sq_sub_sin_sq_mul_nonneg {A B : ℝ} {f : ℝ → ℝ}
    (hint : IntervalIntegrable (fun t ↦ A * Real.cos t ^ 2 - Real.sin t ^ 2 * f t)
      volume 0 Real.pi)
    (hbound : ∀ t ∈ Ioo 0 Real.pi, B ≤ f t)
    (hindex : 0 ≤ ∫ t in 0..Real.pi, A * Real.cos t ^ 2 - Real.sin t ^ 2 * f t) :
    B ≤ A := by
  have hcomp : (∫ t in 0..Real.pi, A * Real.cos t ^ 2 - Real.sin t ^ 2 * f t) ≤
      ∫ t in 0..Real.pi, A * Real.cos t ^ 2 - B * Real.sin t ^ 2 := by
    have hc : Continuous (fun t : ℝ ↦ A * Real.cos t ^ 2 - B * Real.sin t ^ 2) := by fun_prop
    apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hint
      (hc.intervalIntegrable _ _)
    intro t ht
    nlinarith [mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg (Real.sin t))]
  rw [integral_const_mul_cos_sq_sub_const_mul_sin_sq_zero_pi] at hcomp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith [hindex.trans hcomp]) Real.pi_pos)

end TauCeti
