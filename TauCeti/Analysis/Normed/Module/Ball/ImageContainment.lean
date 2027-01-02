/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Balls contained in the image of a ball

If a map sends an open ball to an open set and the closed ball to a closed set, a connected set
meeting the image of the open ball and missing the image of the boundary sphere lies in the image
of the open ball. This gives stability of the image of a ball under small perturbations.

## Main results

* `IsPreconnected.subset_image_ball`: a preconnected set avoiding the image of the sphere and
  meeting the image of the open ball is contained in the latter.
* `TauCeti.ball_subset_image_ball`: the case of a ball in a real normed space.
* `TauCeti.ball_subset_image_of_dist_lt`: a map close to one covering a ball covers a smaller ball.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to a pseudometric source and an arbitrary target.
-/

public section

open Set Metric

/-- Suppose `k` maps the open ball `ball x r` to an open set and the closed ball to a closed set.
If a preconnected set meets the image of the open ball and misses the image of the sphere, then it
lies in the image of the open ball. -/
theorem IsPreconnected.subset_image_ball {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {s : Set F} (hs : IsPreconnected s) {k : E → F} {x : E} {r : ℝ}
    (hopen : IsOpen (k '' ball x r)) (hclosed : IsClosed (k '' closedBall x r))
    (hmeet : (s ∩ k '' ball x r).Nonempty) (hsphere : ∀ z ∈ sphere x r, k z ∉ s) :
    s ⊆ k '' ball x r := by
  refine hs.subset_left_of_subset_union hopen hclosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun v hv => ?_) hmeet
  by_cases h : v ∈ k '' closedBall x r
  · obtain ⟨z, hz, rfl⟩ := h
    rcases (mem_closedBall.mp hz).lt_or_eq with hlt | heq
    · exact Or.inl ⟨z, hlt, rfl⟩
    · exact absurd hv (hsphere z heq)
  · exact Or.inr h

namespace TauCeti

variable {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A ball avoiding the image of the sphere and meeting the image of the open ball lies in the
latter, if `k` maps the open ball to an open set and the closed ball to a closed set. -/
theorem ball_subset_image_ball {k : E → F} {x : E} {r δ : ℝ} {y : F}
    (hopen : IsOpen (k '' ball x r)) (hclosed : IsClosed (k '' closedBall x r))
    (hmeet : (ball y δ ∩ k '' ball x r).Nonempty)
    (hsphere : ∀ z ∈ sphere x r, k z ∉ ball y δ) : ball y δ ⊆ k '' ball x r :=
  (convex_ball _ _).isPreconnected.subset_image_ball hopen hclosed hmeet hsphere

/-- Let `g` be injective on a closed ball and let the image of the open ball under `g` contain the
closed ball of radius `δ` about `g y₀`. If `k` is continuous on the closed ball, maps the open
ball to an open set and is within `δ / 2` of `g` on the closed ball, then `k` covers the ball of
radius `δ / 2` about `g y₀`. -/
theorem ball_subset_image_of_dist_lt [ProperSpace E] {g k : E → F} {y₀ : E} {ε δ : ℝ}
    (hε : 0 < ε) (hk : ContinuousOn k (closedBall y₀ ε)) (hg : InjOn g (closedBall y₀ ε))
    (hopen : IsOpen (k '' ball y₀ ε)) (hcover : closedBall (g y₀) δ ⊆ g '' ball y₀ ε)
    (hclose : ∀ y ∈ closedBall y₀ ε, dist (k y) (g y) < δ / 2) :
    ball (g y₀) (δ / 2) ⊆ k '' ball y₀ ε := by
  have h₀ := hclose y₀ (mem_closedBall_self hε.le)
  refine ball_subset_image_ball hopen
    ((isCompact_closedBall y₀ ε).image_of_continuousOn hk).isClosed
    ⟨k y₀, mem_ball.mpr h₀, y₀, mem_ball_self hε, rfl⟩ fun y hy hv => ?_
  have hy' : y ∈ closedBall y₀ ε := sphere_subset_closedBall hy
  have hm : g y ∈ closedBall (g y₀) δ := by
    rw [mem_closedBall]
    have h₁ := dist_triangle (g y) (k y) (g y₀)
    have h₂ := hclose y hy'
    rw [dist_comm] at h₂
    have h₃ := mem_ball.mp hv
    linarith
  obtain ⟨z, hz, hzy⟩ := hcover hm
  rw [hg (ball_subset_closedBall hz) hy' hzy, mem_ball, mem_sphere.mp hy] at hz
  exact lt_irrefl _ hz

end TauCeti
