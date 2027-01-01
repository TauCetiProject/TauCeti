/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bounds for a `C¹` map near a point

A map which is `C¹` at a point is `C¹` on a ball around it, on which its derivative is bounded and
its values are close to its value at the point. The bounds for the derivatives of higher order of a
`C^n` map near a point are `ContDiffAt.exists_ball_bound_iteratedFDeriv`, in
`TauCeti.Analysis.Calculus.ContDiff.Bounds`.

## Main results

* `ContDiffAt.exists_ball_norm_fderiv_le`: on some ball around a point where a map is `C¹`, it is
  `C¹` with bounded derivative and its values are within a given distance of its value at the point.
* `ContDiffAt.exists_eventually_norm_le_and_norm_sub_le`: a `C¹` map is bounded and Lipschitz near a
  point, with one constant for all pairs of points near it.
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

/-- A map that is `C¹` at `x` is bounded and Lipschitz near `x`: one constant `M ≥ 1` bounds the
norms of its values at two points near `x`, and the norm of their difference by `M` times the
distance of the points. -/
theorem ContDiffAt.exists_eventually_norm_le_and_norm_sub_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} (hf : ContDiffAt 𝕜 1 f x) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ y : E × E in 𝓝 (x, x),
      ‖f y.1‖ ≤ M ∧ ‖f y.2‖ ≤ M ∧ ‖f y.2 - f y.1‖ ≤ M * ‖y.2 - y.1‖ := by
  obtain ⟨L, t, ht, hL⟩ := hf.exists_lipschitzOnWith
  have hb := hf.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have h0 := norm_nonneg (f x)
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  refine ⟨L + (‖f x‖ + 1), by linarith, ?_⟩
  filter_upwards [prod_mem_nhds (inter_mem ht hb) (inter_mem ht hb)] with y ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [Set.mem_ofPred_eq] at h2 h4
  refine ⟨by linarith, by linarith, (hL.norm_sub_le h3 h1).trans ?_⟩
  gcongr
  linarith
