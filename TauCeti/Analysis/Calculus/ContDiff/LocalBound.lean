/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Bounds for a `C¹` map near a point

A map which is `C¹` at a point is `C¹` on a ball around it, on which its derivative is bounded and
its values are close to its value at the point. The bounds for the derivatives of higher order of a
`C^n` map near a point are `ContDiffAt.exists_ball_bound_iteratedFDeriv`, in
`TauCeti.Analysis.Calculus.ContDiff.Bounds`.

## Main results

* `ContDiffAt.exists_ball_norm_fderiv_le`: on some ball around a point where a map is `C¹`, it is
  `C¹` with bounded derivative and its values are within a given distance of its value at the point.
-/

public section

open Filter Metric
open scoped NNReal Topology

/-- On some ball around a point `x` at which `f` is `C¹`, the map `f` is `C¹`, its derivative is
bounded by a single constant, and its values are within `r` of `f x`. -/
theorem ContDiffAt.exists_ball_norm_fderiv_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} (hf : ContDiffAt 𝕜 1 f x) {r : ℝ} (hr : 0 < r) :
    ∃ σ > 0, ∃ C : ℝ≥0, ∀ y ∈ ball x σ,
      ContDiffAt 𝕜 1 f y ∧ ‖fderiv 𝕜 f y‖ ≤ C ∧ f y ∈ closedBall (f x) r := by
  have hC : ∀ᶠ y in 𝓝 x, ‖fderiv 𝕜 f y‖ ≤ (‖fderiv 𝕜 f x‖₊ + 1 : ℝ≥0) :=
    ((hf.continuousAt_fderiv one_ne_zero).norm.eventually_lt_const (by simp)).mono fun _ h ↦ h.le
  obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.eventually (by simp)).and
    (hC.and (hf.continuousAt.eventually (closedBall_mem_nhds _ hr))))
  exact ⟨σ, hσ, _, hball⟩
