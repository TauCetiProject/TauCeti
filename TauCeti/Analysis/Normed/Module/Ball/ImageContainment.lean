/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.ImageCoverage

/-!
# Balls contained in the image of a ball

If a map sends an open ball to an open set and the closed ball to a closed set, a ball meeting the
image of the open ball and missing the image of the boundary sphere lies in the image of the open
ball (the normed space case of `IsPreconnected.subset_image_ball`). This gives stability of the
image of a ball under small perturbations.

## Main results

* `IsOpen.ball_subset_image_ball`: a ball avoiding the image of the sphere and meeting the image
  of the open ball is contained in the latter.
* `IsOpen.ball_subset_image_of_dist_lt`: a map close on a sphere to one which moves that sphere far
  from the image of the centre covers a ball.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Germ.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to a pseudometric source and a real normed target.
-/

public section

open Set Metric

/-- A ball avoiding the image of the sphere and meeting the image of the open ball lies in the
latter, if `k` maps the open ball to an open set and the closed ball to a closed set. -/
theorem IsOpen.ball_subset_image_ball {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {k : E → F} {x : E} {r δ : ℝ} {y : F}
    (hopen : IsOpen (k '' ball x r))
    (hclosed : IsClosed (k '' closedBall x r)) (hmeet : (ball y δ ∩ k '' ball x r).Nonempty)
    (hsphere : ∀ z ∈ sphere x r, k z ∉ ball y δ) : ball y δ ⊆ k '' ball x r :=
  (convex_ball _ _).isPreconnected.subset_image_ball hopen
    (closure_minimal (image_mono ball_subset_closedBall) hclosed) hmeet hsphere

/-- Let `0 < ε` and suppose that `g` moves every point of the sphere of radius `ε` about `y₀` at
least `δ` away from `g y₀`. Suppose that `k` maps the open ball to an open set and the closed ball
to a closed set, is within `δ / 2` of `g` on the sphere and closer than that to `g y₀` at the
centre. Then `k` covers the open ball of radius `δ / 2` about `g y₀`. -/
theorem IsOpen.ball_subset_image_of_dist_lt {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {g k : E → F} {y₀ : E} {ε δ : ℝ}
    (hopen : IsOpen (k '' ball y₀ ε)) (hclosed : IsClosed (k '' closedBall y₀ ε)) (hε : 0 < ε)
    (hsep : ∀ y ∈ sphere y₀ ε, δ ≤ dist (g y) (g y₀)) (h₀ : dist (k y₀) (g y₀) < δ / 2)
    (hsphere : ∀ y ∈ sphere y₀ ε, dist (k y) (g y) ≤ δ / 2) :
    ball (g y₀) (δ / 2) ⊆ k '' ball y₀ ε :=
  hopen.ball_subset_image_ball hclosed ⟨k y₀, mem_ball.mpr h₀, y₀, mem_ball_self hε, rfl⟩
    fun y hy hv => by
      have h := dist_triangle_left (g y) (g y₀) (k y)
      linarith [hsep y hy, hsphere y hy, mem_ball.mp hv]
