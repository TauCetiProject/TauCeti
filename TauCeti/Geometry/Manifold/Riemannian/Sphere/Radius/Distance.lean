/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-!
# Intrinsic distance on a round sphere of positive radius

In positive dimension, the metric obtained from the unit round sphere by multiplication by `r²`
has intrinsic distance equal to `r` times the central angle. In dimension zero, the two
antipodal points have infinite intrinsic distance.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle InnerProductGeometry Manifold Metric Module
open scoped ContDiff ENNReal Manifold TauCeti

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- In positive dimension, intrinsic distance on the round sphere of radius `r` is `r` times the
angle. The two antipodes of the zero-dimensional sphere have infinite intrinsic distance. -/
theorem riemannianEDist_sphereRoundMetricOfRadius (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (p q : sphere (0 : E) 1) :
    riemannianEDist (𝓡 n)
      (WithMetric.toWithMetric (sphereRoundMetricOfRadius (E := E) (n := n) r hr) p)
      (WithMetric.toWithMetric (sphereRoundMetricOfRadius (E := E) (n := n) r hr) q) =
        ENNReal.ofReal r * ENNReal.ofReal (angle (p : E) (q : E)) := by
  let g₀ := (sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top
  have hd := g₀.riemannianEDist_rescale_const_sq hr p q
  rw [g₀.riemannianEDist_toWithMetric_eq] at hd
  dsimp only [g₀] at hd
  rw [sphereRoundMetric_ofLE_riemannianBundle_eq, riemannianEDist_sphere hn p q] at hd
  exact (sphereRoundMetricOfRadius_def (E := E) (n := n) hr).symm ▸ hd

end TauCeti
