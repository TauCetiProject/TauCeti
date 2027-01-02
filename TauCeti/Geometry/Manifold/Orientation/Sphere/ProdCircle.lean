/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Prod
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic

/-!
# Orientability of `Sⁿ × S¹`

Let `E` be a real inner product space of dimension `n + 1`. The product `Sⁿ × S¹` of its unit sphere
and the unit circle of `ℂ`, charted on `ℝⁿ⁺¹` by the Euclidean product charts
`TauCeti.prodEuclideanChartedSpace`, is an orientable `(n + 1)`-manifold
(`TauCeti.orientable_sphere_prod_circle`): both factors are orientable, and so is a product of
orientable manifolds in these charts. For `n = 2` this is the orientable two-sphere bundle `S² × S¹`
over the circle, one of the prime factors of closed orientable three-manifolds.
-/

public section

open Metric Module
open scoped Manifold

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **`Sⁿ × S¹` is orientable** for the Euclidean product charts on `ℝⁿ⁺¹`. -/
theorem orientable_sphere_prod_circle : Orientable (𝓡 (n + 1)) (sphere (0 : E) 1 × Circle) :=
  have := orientable_sphere (E := E) (n := n)
  orientable_prodEuclideanChartedSpace

end TauCeti
