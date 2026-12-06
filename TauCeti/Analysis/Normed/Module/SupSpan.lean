/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Distances to a subspace enlarged by one vector

In a normed space, adjoining one vector to a subspace `W` absorbs a deterministic shift: for every
scalar `a`, `‖a‖ dist(y, W ⊔ span {a⁻¹ • u}) ≤ dist(u + a • y, W)`. For `a ≠ 0` the right side is
`‖a‖ dist(y + a⁻¹ • u, W)`, because rescaling by `a⁻¹` maps `W` onto itself, and translating `W`
by `-a⁻¹ • u` stays inside `W ⊔ span {a⁻¹ • u}`. For `a = 0` the left side vanishes.

## Main results

* `Submodule.norm_mul_infDist_sup_span_singleton_le_infDist_add_smul`: the distance from
  `u + a • y` to `W` dominates `‖a‖` times the distance from `y` to `W ⊔ span {a⁻¹ • u}`.
-/

public section

namespace Submodule

open scoped Pointwise

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Adjoining one vector to a subspace absorbs a deterministic shift: the distance from
`u + a • y` to `W` is at least `‖a‖` times the distance from `y` to `W ⊔ span {a⁻¹ • u}`. -/
theorem norm_mul_infDist_sup_span_singleton_le_infDist_add_smul (W : Submodule 𝕜 E)
    (u y : E) (a : 𝕜) :
    ‖a‖ * Metric.infDist y (W ⊔ span 𝕜 {a⁻¹ • u} : Submodule 𝕜 E) ≤
      Metric.infDist (u + a • y) W := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Metric.infDist_nonneg]
  -- Rescale by `a⁻¹`, which maps `W` onto itself.
  have hscale : Metric.infDist (u + a • y) W = ‖a‖ * Metric.infDist (a⁻¹ • u + y) W := by
    rw [← _root_.infDist_smul₀, ← coe_pointwise_smul, smul_eq_self_of_isUnit ha.isUnit,
      smul_add, smul_inv_smul₀ ha]
  rw [hscale]
  gcongr
  -- Each point `p` of `W` gives the point `p - a⁻¹ • u` of the enlarged subspace.
  refine (Metric.le_infDist ⟨0, W.zero_mem⟩).2 fun p hp ↦ ?_
  have hmem : p - a⁻¹ • u ∈ W ⊔ span 𝕜 {a⁻¹ • u} :=
    sub_mem (mem_sup_left hp) (mem_sup_right (subset_span rfl))
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel

end Submodule
