/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety

/-!
# Examples: the mean curvature vector of the sphere of radius two

The sphere of radius two in a Euclidean space `E`, `dim E = n + 1`, is the image of the unit
sphere `Sⁿ` under `x ↦ 2x`. The metric that this map induces is `4 g`, for the round metric `g` of
`Sⁿ`, so the sphere of radius two is the copy `TauCeti.WithMetric (g.constSqRescale _)` of `Sⁿ`
carrying `2² g`, immersed by `x ↦ 2x`. By the homothety formula
`TauCeti.immersionMeanCurvatureVector_const_smul_rescale` and the unit sphere's `H = -x`, its mean
curvature vector at `2x` is `-x / 2` (`TauCeti.immersionMeanCurvatureVector_two_smul_sphere`). The
outward unit normal of the sphere of radius two at `2x` is `ν = x`, so `H = -ν / 2`, while the
unit sphere has `H = -ν`: the mean curvature of a round sphere is the inverse of its radius.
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
    (p : WithMetric ((sphereRoundMetric (E := E) (n := n)).constSqRescale two_ne_zero)) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
        (fun q : WithMetric ((sphereRoundMetric (E := E) (n := n)).constSqRescale two_ne_zero) ↦
          (2 : ℝ) • (q.ofWithMetric : E)) p : E) =
      -(2 : ℝ)⁻¹ • (p.ofWithMetric : E) := by
  rw [immersionMeanCurvatureVector_const_smul_rescale two_ne_zero (fun _ _ _ ↦ rfl) p
    contMDiff_coe_sphere.contMDiffAt, immersionMeanCurvatureVector_subtypeVal_sphere hn]
  change (2 : ℝ)⁻¹ • -(p.ofWithMetric : E) = -(2 : ℝ)⁻¹ • (p.ofWithMetric : E)
  rw [smul_neg, neg_smul]

end TauCeti
