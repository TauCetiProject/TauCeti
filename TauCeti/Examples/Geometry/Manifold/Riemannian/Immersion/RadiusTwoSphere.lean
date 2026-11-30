/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety

/-!
# Example: the mean curvature vector of the sphere of radius two

The sphere of radius two in a Euclidean space `E`, `dim E = n + 1`, is the copy
`TauCeti.WithMetric` of the unit sphere `Sⁿ` carrying `2² g`, for the round metric `g`, immersed by
`x ↦ 2x`. By the radius-`r` formula `TauCeti.immersionMeanCurvatureVector_const_smul_sphere`, its
mean curvature vector at `2x` is `-x / 2`. The outward unit normal at `2x` is `ν = x`, so the
sphere of radius two has `H = -ν / 2` (`TauCeti.immersionMeanCurvatureVector_two_smul_sphere`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **The mean curvature vector of the sphere of radius two** is `H = -ν / 2` at `2x`, where
`ν = x` is the outward unit normal: the sphere of radius two is the unit sphere `Sⁿ`, `n > 0`,
carrying the metric `2² g` induced by `x ↦ 2x`. -/
theorem immersionMeanCurvatureVector_two_smul_sphere (hn : n ≠ 0)
    (p : WithMetric ((sphereRoundMetric (E := E) (n := n)).rescale (fun _ ↦ 2 ^ 2) contMDiff_const
      fun _ ↦ by positivity)) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
        (fun q : WithMetric ((sphereRoundMetric (E := E) (n := n)).rescale (fun _ ↦ 2 ^ 2)
          contMDiff_const fun _ ↦ by positivity) ↦ (2 : ℝ) • (q.ofWithMetric : E)) p : E) =
      -(2 : ℝ)⁻¹ • (p.ofWithMetric : E) :=
  immersionMeanCurvatureVector_const_smul_sphere hn two_ne_zero p

end TauCeti
