/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

/-!
# The round metric of the unit sphere as a nondegenerate metric

The Levi-Civita connection of the unit sphere is a Levi-Civita connection of the nondegenerate
metric underlying the round metric `TauCeti.sphereRoundMetric`, in every regularity class `C^k`.
This is the form in which the sphere enters as the fibre of a Lorentzian warped product. The
curvature formulas of the sphere are restated for the pairing of this metric.

## Main results

* `TauCeti.isLeviCivitaConnection_sphereRoundMetric`: the Levi-Civita connection.
* `TauCeti.curvatureTensor_sphere_eq_sphereRoundMetric_inner_smul_sub` and
  `TauCeti.ricciTensor_sphere_eq_mul_sphereRoundMetric_inner`: its curvature and Ricci tensors.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Theorem 8.34 (the round sphere has constant sectional curvature).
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

/-- The round metric has constant curvature `1`, in terms of `sphereRoundMetric`. -/
theorem curvatureTensor_sphere_eq_sphereRoundMetric_inner_smul_sub (p : sphere (0 : E) 1)
    (u v w : TangentSpace (𝓡 n) p) :
    (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).curvatureTensor p u v w =
      sphereRoundMetric.inner p v w • u - sphereRoundMetric.inner p u w • v := by
  rw [curvatureTensor_sphere, inner_tangentSpace_sphere, inner_tangentSpace_sphere,
    sphereRoundMetric_inner, sphereRoundMetric_inner]

/-- The Ricci tensor of the round `n`-sphere is `n - 1` times `sphereRoundMetric`. -/
theorem ricciTensor_sphere_eq_mul_sphereRoundMetric_inner (p : sphere (0 : E) 1)
    (u v : TangentSpace (𝓡 n) p) :
    (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)).ricciTensor p u v =
      ((n : ℝ) - 1) * sphereRoundMetric.inner p u v := by
  rw [ricciTensor_sphere, inner_tangentSpace_sphere, sphereRoundMetric_inner]

end TauCeti
