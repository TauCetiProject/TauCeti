/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hölder quotients of a differentiable map at a point

For `α < 1`, the `α`-Hölder difference quotients `dist (f x) (f x₀) / dist x x₀ ^ α` of a map `f`
differentiable at `x₀` tend to `0` as `x → x₀`: since `dist (f x) (f x₀)` is `O(dist x x₀)` near
`x₀`, they are `O(dist x x₀ ^ (1 - α))`.

## Main results

* `DifferentiableAt.tendsto_dist_div_rpow_nhdsNE`: the `α`-Hölder quotients at `x₀` of a map
  differentiable at `x₀` tend to `0`, for `α < 1`.
-/

public section

open Filter
open scoped NNReal Topology

/-- For `α < 1`, the `α`-Hölder difference quotients at `x₀` of a function differentiable at `x₀`
tend to `0`: they are `O(dist x x₀ ^ (1 - α))`. -/
theorem DifferentiableAt.tendsto_dist_div_rpow_nhdsNE {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x₀ : E} {α : ℝ≥0} (hf : DifferentiableAt 𝕜 f x₀) (hα : α < 1) :
    Tendsto (fun x ↦ dist (f x) (f x₀) / dist x x₀ ^ (α : ℝ)) (𝓝[≠] x₀) (𝓝 0) := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα)
  obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
  -- The bound `C dist x x₀ ^ (1 - α)` tends to `0`.
  have hlim : Tendsto (fun x ↦ C * dist x x₀ ^ (1 - (α : ℝ))) (𝓝[≠] x₀) (𝓝 0) := by
    have hd : Tendsto (fun x ↦ dist x x₀) (𝓝 x₀) (𝓝 0) :=
      (continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)
    have h := ((Real.continuous_rpow_const hα'.le).tendsto 0).comp hd
    rw [Real.zero_rpow hα'.ne'] at h
    simpa using (h.const_mul C).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hC] with x hx hxC
  have hd : 0 < dist x x₀ := dist_pos.2 hx
  have hpos : 0 < dist x x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hd _
  rw [div_le_iff₀ hpos, mul_assoc, ← Real.rpow_add hd, sub_add_cancel, Real.rpow_one,
    dist_eq_norm, dist_eq_norm]
  exact hxC
