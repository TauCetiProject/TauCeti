/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# A first-order remainder estimate uniform over a family of maps

`UniformContinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt` bounds the first-order
remainder `‖G x₁ - G x₂ - G' x₀ (x₁ - x₂)‖` of a single map `G` by `c ‖x₁ - x₂‖` on every ball of
radius at most `η` inside `s`, when the derivative `G'` is uniformly continuous on `s`. This file
proves the same estimate for a family of maps `G i`, with one radius `η` serving every member,
when the family of derivatives `G' i` is uniformly equicontinuous on `s`.

Such families arise as the maps `x ↦ V t x` of a time-dependent vector field `V`, where the
estimate at every time at once is what makes the nonlinear superposition `ξ ↦ (t ↦ V t (ξ t))`
strictly differentiable on spaces of paths.

## Main results

* `UniformEquicontinuousOn.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt`: the uniform
  remainder estimate for a family whose derivatives are uniformly equicontinuous.
-/

public section

namespace UniformEquicontinuousOn

open Metric

/-- **A first-order remainder estimate uniform over a family.** Let each `G i` have derivative
`G' i x` at every point `x` of `s`, with the family `G'` uniformly equicontinuous on `s`. Then for
every `c > 0` there is `η > 0` such that on every ball of radius `r ≤ η` contained in `s`, with
centre `x₀`, the first-order remainder of every `G i` against `G' i x₀` is at most `c` times the
increment: `‖G i x₁ - G i x₂ - G' i x₀ (x₁ - x₂)‖ ≤ c ‖x₁ - x₂‖`. The radius `η` depends neither on
`x₀` nor on `i`. Derivatives may be taken over a real or complex scalar field. -/
theorem exists_pos_norm_image_sub_sub_le_of_hasFDerivAt {𝕜 ι X Y : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : ι → X → Y} {G' : ι → X → X →L[𝕜] Y}
    {s : Set X} (hG' : UniformEquicontinuousOn G' s)
    (hGs : ∀ i, ∀ x ∈ s, HasFDerivAt (G i) (G' i x) x) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ i x₀ r, r ≤ η → ball x₀ r ⊆ s → ∀ x₁ ∈ ball x₀ r, ∀ x₂ ∈ ball x₀ r,
      ‖G i x₁ - G i x₂ - G' i x₀ (x₁ - x₂)‖ ≤ c * ‖x₁ - x₂‖ := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  -- One radius `η` within which every `G' i` varies by less than `c` on `s`.
  obtain ⟨η, hη, hG'η⟩ := (uniformity_basis_dist.inf_principal (s ×ˢ s)).eventually_iff.1
    ((uniformity_basis_dist.uniformEquicontinuousOn_iff_right).1 hG' c hc)
  refine ⟨η, hη, fun i x₀ r hr hs x₁ h₁ x₂ h₂ ↦ ?_⟩
  have hx₀ : x₀ ∈ s := hs (mem_ball_self (dist_nonneg.trans_lt h₁))
  exact (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x hx ↦ (hGs i x (hs hx)).hasFDerivWithinAt)
    (fun x hx ↦ by
      rw [← dist_eq_norm]
      exact (hG'η (x := (x, x₀)) ⟨(mem_ball.1 hx).trans_le hr, hs hx, hx₀⟩ i).le)
    h₂ h₁

end UniformEquicontinuousOn
