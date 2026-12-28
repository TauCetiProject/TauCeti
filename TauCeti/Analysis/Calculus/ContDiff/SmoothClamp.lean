/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth maps of the line to a neighbourhood of an interval

For a closed interval `[a, b]` and `ε > 0` there is a smooth map from the line to
`[a - ε, b + ε]` which is the identity near `[a, b]` and has bounded derivative: the smooth cutoff
of the identity `TauCeti.exists_contDiff_cutoff_self` at the midpoint. Composing with it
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
  set m := (a + b) / 2 with hm
  obtain ⟨ψ, hψ, hball, hid, hout⟩ := exists_contDiff_cutoff_self m
    (r := (b - a) / 2 + ε / 2) (ε := (b - a) / 2 + ε) (by linarith) (by linarith)
  refine ⟨ψ, hψ, fun t ht ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hmem : t ∈ Metric.ball m ((b - a) / 2 + ε / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with r hr
    exact hid r (Metric.ball_subset_closedBall hr)
  · have h := hball t
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  · -- `ψ - m` has compact support, so its derivative, which is that of `ψ`, is bounded.
    have hsupp : HasCompactSupport fun t ↦ ψ t - m :=
      .intro (isCompact_closedBall m ((b - a) / 2 + ε)) fun t ht ↦
        sub_eq_zero.2 (hout t fun h ↦ ht (Metric.ball_subset_closedBall h))
    obtain ⟨B, hB⟩ := hsupp.deriv.exists_bound_of_continuous
      ((hψ.sub contDiff_const).continuous_deriv (by simp))
    exact ⟨B, fun t ↦ by simpa only [deriv_sub_const] using hB t⟩

end TauCeti
