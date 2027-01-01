/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Lifting the boundary loop of a disc through a smooth embedding

Let `i : N → V` be a smooth embedding of a manifold into a real normed space, and let `u` be a map
on a closed disc in `ℂ` with values in `V`, `C¹` up to the boundary circle, which sends that circle
into `i(N)`. The boundary loop of `u` is then `i` composed with a loop in `N`, which is `C¹` because
smoothness of a map into `N` can be tested after composing with a smooth embedding
(`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`).

## Main results

* `Manifold.IsSmoothEmbedding.exists_contMDiff_lift_circleMap`: the boundary loop of a disc on a
  smoothly embedded submanifold lifts to a `C¹` loop in it.
-/

public section

open Function Metric Set
open scoped Real Manifold ContDiff

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℂ → V} {z₀ : ℂ} {b : ℝ}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {i : N → V}

/-- **Lifting the boundary loop of a disc.** The boundary loop of a disc of nonnegative radius,
`C¹` up to its boundary circle, whose boundary lies on a smoothly embedded submanifold `i : N → V`,
lifts along `i` to a `C¹` curve `c` in `N`, which traces the loop `t ↦ c (2π t - π)` over one
turn. -/
theorem IsSmoothEmbedding.exists_contMDiff_lift_circleMap
    (hi : IsSmoothEmbedding I' 𝓘(ℝ, V) ∞ i) (hb : 0 ≤ b) (hu : ContDiffOn ℝ 1 u (closedBall z₀ b))
    (hbd : ∀ θ, u (circleMap z₀ b θ) ∈ range i) :
    ∃ c : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I' 1 c ∧ (∀ θ, u (circleMap z₀ b θ) = i (c θ)) ∧
      ∃ γ : Path (c (-π)) (c (-π)), ∀ t : unitInterval, γ t = c (2 * π * t - π) := by
  choose c hc using hbd
  have hlift (θ : ℝ) : u (circleMap z₀ b θ) = i (c θ) := (hc θ).symm
  -- A curve into a smoothly embedded submanifold is `C¹` when its image in `V` is.
  have hcd : ContMDiff 𝓘(ℝ, ℝ) I' 1 c := by
    refine ((hi.of_le (by simp)).contMDiff_iff_comp).2 ?_
    rw [show i ∘ c = fun θ ↦ u (circleMap z₀ b θ) from funext hc]
    exact contMDiff_iff_contDiff.mpr
      (hu.comp_contDiff (contDiff_circleMap z₀ b) (circleMap_mem_closedBall z₀ hb))
  -- The boundary circle closes up after one turn, and `i` is injective, so `c` does too.
  have hloop : c (2 * π * 1 - π) = c (-π) := hi.isEmbedding.injective <| by
    rw [← hlift, ← hlift, show 2 * π * 1 - π = -π + 2 * π by ring, periodic_circleMap]
  exact ⟨c, hcd, hlift, Path.ofLine (f := fun t ↦ c (2 * π * t - π))
    (hcd.continuous.comp (by fun_prop)).continuousOn (by simp) hloop, fun t ↦ by simp [Path.ofLine]⟩

end Manifold
