/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Smooth maps of the line to a neighbourhood of an interval

For a closed interval `[a, b]` and `ε > 0` there is a smooth map from the line to
`[a - ε, b + ε]` which is the identity near `[a, b]` and has bounded derivative. Composing with it
extends a function defined on a neighbourhood of `[a, b]` to the line, without changing it near
`[a, b]` and with control of its derivatives; `max a (min b t)` does this only for continuous
functions.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

/-- For `ε > 0`, there is a smooth map of the line to `[a - ε, b + ε]`, with bounded derivative,
which is the identity near every point of `[a, b]`. -/
theorem exists_contDiff_eventuallyEq_id_and_mem_Icc {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ∈ Icc a b, ψ =ᶠ[𝓝 t] id) ∧
      (∀ t, ψ t ∈ Icc (a - ε) (b + ε)) ∧ ∃ B, ∀ t, ‖deriv ψ t‖ ≤ B := by
  set m := (a + b) / 2
  let χ : ContDiffBump m := ⟨(b - a) / 2 + ε / 2, (b - a) / 2 + ε, by linarith, by linarith⟩
  have hsmooth : ContDiff ℝ ∞ fun t ↦ χ t * (t - m) :=
    χ.contDiff.mul (contDiff_id.sub contDiff_const)
  have hsupp : HasCompactSupport fun t ↦ χ t * (t - m) := χ.hasCompactSupport.mul_right
  refine ⟨fun t ↦ m + χ t * (t - m), contDiff_const.add hsmooth, fun t ht ↦ ?_, fun t ↦ ?_, ?_⟩
  · -- The bump function is one on a neighbourhood of `[a, b]`.
    have hmem : t ∈ Metric.ball m ((b - a) / 2 + ε / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> simp only [m] <;> linarith [ht.1, ht.2]
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with r hr
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)]
    simp
  · beta_reduce
    have h : |χ t * (t - m)| ≤ (b - a) / 2 + ε := by
      by_cases ht : t ∈ Metric.ball m ((b - a) / 2 + ε)
      · rw [Metric.mem_ball, Real.dist_eq] at ht
        rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans ht.le
      · rw [χ.zero_of_le_dist (not_lt.1 ht), zero_mul, abs_zero]
        linarith
    rw [abs_le] at h
    constructor <;> simp only [m] at h ⊢ <;> linarith [h.1, h.2]
  · obtain ⟨B, hB⟩ := hsupp.deriv.exists_bound_of_continuous
      (hsmooth.continuous_deriv (by simp))
    exact ⟨B, fun t ↦ by rw [deriv_const_add]; exact hB t⟩

end TauCeti
