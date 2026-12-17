/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Paraboloid.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Basic

/-!
# The paraboloid in polar coordinates

Away from its vertex the paraboloid `z = x² + y²` is the surface of revolution of the profile
`v ↦ (v, v²)`. In polar coordinates `(θ, r)` its Cartesian graph `TauCeti.Manifold.paraboloidGraph`
is the revolution parametrization `(θ, r) ↦ (r cos θ, r sin θ, r²)`
(`TauCeti.Manifold.paraboloidGraph_polar`). The profile has squared speed `1 + 4r²`
(`TauCeti.SurfaceOfRevolution.profileSpeedSq_id_sq`), so the metric induced by the graph is
`r² dθ² + (1 + 4r²) dr²` in polar coordinates
(`TauCeti.Manifold.inner_fderiv_paraboloidGraph_polar`): `dz = 2r dr`, and
`dx² + dy² = dr² + r² dθ²`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*,
  [electronic edition](https://academicweb.nd.edu/~lnicolae/Lectures.pdf),
  Example 5.1.16, p. 211 (the metric of a surface of revolution).
-/

public section

namespace TauCeti

/-- The profile `v ↦ (v, v²)` of the paraboloid has squared speed `1 + 4v²`. -/
@[simp]
theorem SurfaceOfRevolution.profileSpeedSq_id_sq (v : ℝ) :
    SurfaceOfRevolution.profileSpeedSq id (· ^ 2) v = 1 + 4 * v ^ 2 := by
  simp [SurfaceOfRevolution.profileSpeedSq_def]
  ring

namespace Manifold

/-- In polar coordinates `(θ, r)`, the Cartesian graph of the paraboloid `z = x² + y²` is the
surface of revolution of the profile `v ↦ (v, v²)`. -/
theorem paraboloidGraph_polar (θ r : ℝ) :
    paraboloidGraph !₂[r * Real.cos θ, r * Real.sin θ] =
      SurfaceOfRevolution.parametrization id (· ^ 2) (θ, r) := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp [paraboloidGraph_apply]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- **The paraboloid metric in polar coordinates.** The metric induced by the Cartesian graph of
the paraboloid `z = x² + y²` is `r² dθ² + (1 + 4r²) dr²` in polar coordinates `(θ, r)`. -/
theorem inner_fderiv_paraboloidGraph_polar (p w z : ℝ × ℝ) :
    inner ℝ
        (fderiv ℝ (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          p w)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          p z) =
      p.2 ^ 2 * w.1 * z.1 + (1 + 4 * p.2 ^ 2) * w.2 * z.2 := by
  have h : (fun q : ℝ × ℝ ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1]) =
      SurfaceOfRevolution.parametrization id (· ^ 2) :=
    funext fun q ↦ paraboloidGraph_polar q.1 q.2
  rw [h, SurfaceOfRevolution.inner_fderiv_parametrization differentiableAt_id (by fun_prop),
    SurfaceOfRevolution.profileSpeedSq_id_sq, id_eq]

end Manifold

end TauCeti
