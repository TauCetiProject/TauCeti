/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A soft lower bound for Laplace integrals

Let `G ≥ 0` be a continuous function with compact support, `e` a continuous phase and `x₀` a point
with `G x₀ > 0`. Laplace's method gives the precise asymptotics of `∫ e^{-t e} G` as `t → ∞` when
`e` has a nondegenerate minimum. For comparison with exponentially small errors a weaker bound,
which assumes nothing about the critical points of `e`, is often enough: for every `η > e x₀` the
integral is at least a positive constant times `e^{-η t}`, because `e ≤ η` near `x₀`.

## Main results

* `TauCeti.exists_pos_forall_mul_exp_neg_le_integral`: the lower bound.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **A soft lower bound for Laplace integrals.** Let `G ≥ 0` be continuous with compact support and
`G x₀ > 0`, and `e` continuous. For every `η > e x₀` the integral of `e^{-t e} G` is at least a
positive constant times `e^{-η t}`, for `t ≥ 0`. -/
theorem exists_pos_forall_mul_exp_neg_le_integral {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] (μ : Measure W) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {G e : W → ℝ} (hG : Continuous G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x, 0 ≤ G x) {x₀ : W} (hG1 : 0 < G x₀) (he : Continuous e) {η : ℝ} (hη : e x₀ < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t →
      a * Real.exp (-(η * t)) ≤ ∫ x, Real.exp (-(t * e x)) * G x ∂μ := by
  -- A continuous function `0 ≤ χ ≤ 1` supported where `e ≤ η`.
  set χ : W → ℝ := fun x ↦ min 1 (max 0 (η - e x))
  have hχ : Continuous χ := by fun_prop
  have hχ0 (x : W) : 0 ≤ χ x := le_min zero_le_one (le_max_left _ _)
  have hHc : HasCompactSupport fun x ↦ χ x * G x := hGc.mul_left
  refine ⟨∫ x, χ x * G x ∂μ, ?_, fun t ht ↦ ?_⟩
  · refine (hχ.mul hG).integral_pos_of_hasCompactSupport_nonneg_ne_zero hHc
      (fun x ↦ mul_nonneg (hχ0 x) (hG0 x)) (x := x₀) ?_
    exact (mul_pos (lt_min one_pos (lt_max_of_lt_right (sub_pos.2 hη))) hG1).ne'
  · rw [← integral_mul_const]
    refine integral_mono (((hχ.mul hG).integrable_of_hasCompactSupport hHc).mul_const _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) hGc.mul_left) fun x ↦ ?_
    dsimp only
    rcases le_or_gt (e x) η with h | h
    · rw [mul_comm]
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) ?_
        (mul_nonneg (hχ0 x) (hG0 x)) (Real.exp_pos _).le
      exact mul_le_of_le_one_left (hG0 x) (min_le_left _ _)
    · have : χ x = 0 := by simp [χ, max_eq_left (sub_neg.2 h).le]
      rw [this, zero_mul, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (hG0 x)

end TauCeti
