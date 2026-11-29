/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety

/-!
# Examples: the mean curvature vector of round spheres, and of the sphere of radius two

For `r ≠ 0`, the sphere of radius `|r|` in a Euclidean space `E`, `dim E = n + 1`, is the image of
the unit sphere `Sⁿ` under `x ↦ r x`. The metric that this map induces is `r² g`, for the round
metric `g` of `Sⁿ`, so this sphere is the copy `TauCeti.WithMetric` of `Sⁿ` carrying `r² g`,
immersed by `x ↦ r x`. By the homothety formula
`TauCeti.immersionMeanCurvatureVector_const_smul_rescale` and the unit sphere's `H = -x`, its mean
curvature vector at `r x` is `-x / r` (`TauCeti.immersionMeanCurvatureVector_const_smul_sphere`):
the mean curvature of a round sphere is the inverse of its radius. For `r = 2` the outward unit
normal at `2x` is `ν = x`, so the sphere of radius two has `H = -ν / 2`
(`TauCeti.immersionMeanCurvatureVector_two_smul_sphere`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **The mean curvature vector of a round sphere**: for `r ≠ 0`, the unit sphere `Sⁿ`, `n > 0`,
carrying the metric `r² g` induced by `x ↦ r x` has mean curvature vector `H = -x / r` at `r x`. -/
theorem immersionMeanCurvatureVector_const_smul_sphere (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (p : WithMetric ((sphereRoundMetric (E := E) (n := n)).rescale (fun _ ↦ r ^ 2) contMDiff_const
      fun _ ↦ by positivity)) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
        (fun q : WithMetric ((sphereRoundMetric (E := E) (n := n)).rescale (fun _ ↦ r ^ 2)
          contMDiff_const fun _ ↦ by positivity) ↦ r • (q.ofWithMetric : E)) p : E) =
      -r⁻¹ • (p.ofWithMetric : E) := by
  rw [immersionMeanCurvatureVector_const_smul_rescale (fun _ _ _ ↦ rfl) hr p
    contMDiff_coe_sphere.contMDiffAt, immersionMeanCurvatureVector_subtypeVal_sphere hn]
  -- The left side is a vector of the tangent space of `E` at `x`, which is `E` by definition but
  -- carries a different instance term, so the sign is moved by `exact` rather than by `rw`.
  exact (smul_neg _ _).trans (neg_smul _ _).symm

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
