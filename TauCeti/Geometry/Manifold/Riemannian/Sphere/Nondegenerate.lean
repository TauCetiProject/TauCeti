/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

/-!
# The round metric of the unit sphere as a nondegenerate metric

The Levi-Civita connection of the unit sphere is a Levi-Civita connection of the nondegenerate
metric underlying the round metric `TauCeti.sphereRoundMetric`, in every regularity class `C^k`.
This is the form in which the sphere enters as the fibre of a Lorentzian warped product.

## Main results

* `TauCeti.isLeviCivitaConnection_sphereRoundMetric`: the Levi-Civita connection.
-/

public section

open Bundle CovariantDerivative Metric Module TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {k : ℕ∞ω}

/-- The Levi-Civita connection of the unit sphere is a Levi-Civita connection of the nondegenerate
metric of class `C^k` underlying the round metric. -/
theorem isLeviCivitaConnection_sphereRoundMetric :
    ((sphereRoundMetric (E := E) (n := n)).ofLE (m := k)
      le_top).toNondegenerateMetric.IsLeviCivitaConnection
        (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) :=
  (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner fun x v w ↦ by
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, ContMDiffRiemannianMetric.ofLE_inner,
      sphereRoundMetric_inner, inner_tangentSpace_sphere]).mpr
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 n))

end TauCeti
