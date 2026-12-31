/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Holomorphic maps are locally Lipschitz

Let `f` be a holomorphic map between complex normed spaces. If `f` is bounded by `M` on
`ball c R`, Cauchy's estimate (`TauCeti.norm_image_sub_le_of_forall_mem_ball_norm_le`) makes it
Lipschitz with constant `M / (R - r)` on every smaller ball `closedBall c r`
(`DifferentiableOn.lipschitzOnWith_of_forall_mem_ball_norm_le`). Since `f` is continuous, it is
bounded near each point of an open domain, so it is Lipschitz near each such point
(`DifferentiableOn.exists_lipschitzOnWith_of_mem_nhds`). This is the holomorphic counterpart of
Mathlib's `ContDiffAt.exists_lipschitzOnWith`; it needs no completeness and assumes only
differentiability.
-/

public section

open Metric Topology
open scoped NNReal

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {f : V → E}

/-- **A bounded holomorphic map is Lipschitz on smaller concentric balls.** If `f` is holomorphic on
`ball c R` and bounded there by `M`, then for `r < R` it is Lipschitz on `closedBall c r` with
constant `M / (R - r)`. -/
theorem DifferentiableOn.lipschitzOnWith_of_forall_mem_ball_norm_le {c : V} {r R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hrR : r < R) (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) :
    LipschitzOnWith (M / (R - r)).toNNReal f (closedBall c r) :=
  .of_dist_le' fun u hu v hv ↦ by
    simpa only [dist_eq_norm] using
      TauCeti.norm_image_sub_le_of_forall_mem_ball_norm_le hf hrR hM hu hv

/-- **A holomorphic map is locally Lipschitz.** If `f` is holomorphic on a neighbourhood of `x`,
then it is Lipschitz on some neighbourhood of `x`. -/
theorem DifferentiableOn.exists_lipschitzOnWith_of_mem_nhds {U : Set V} {x : V}
    (hf : DifferentiableOn ℂ f U) (hU : U ∈ 𝓝 x) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
    ((hf.continuousOn.continuousAt hU).norm.eventually_lt_const (lt_add_one ‖f x‖)))
  exact ⟨_, _, closedBall_mem_nhds x (half_pos hR),
    (hf.mono fun _ hy ↦ (hRU hy).1).lipschitzOnWith_of_forall_mem_ball_norm_le (half_lt_self hR)
      fun _ hy ↦ (hRU hy).2.le⟩
