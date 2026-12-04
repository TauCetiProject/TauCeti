/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Gauss–Bonnet for disks in the Euclidean plane

For a smooth Euclidean disk the area integral of Gaussian curvature vanishes. The signed
geodesic curvature of the boundary, integrated against arclength, contributes `2π` for the inward
unit conormal and `-2π` for the outward one. The circle is parametrized by angle.
-/

public noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory
open scoped ContDiff Manifold Real

namespace TauCeti.Manifold

local instance : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)

private theorem norm_curveVelocity_circleMap (c : ℂ) (R u : ℝ) :
    ‖curveVelocity 𝓘(ℝ, ℂ) (circleMap c R) u‖ = |R| := by
  rw [norm_tangentSpace_vectorSpace, curveVelocity_eq_deriv, deriv_circleMap]
  change ‖circleMap 0 R u * Complex.I‖ = _
  rw [norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]

/-- The area and boundary terms in Gauss–Bonnet for a Euclidean disk, with its radial inward
normal. The smooth parametrization by the angular variable has speed `R`. -/
theorem integral_gaussianCurvature_add_integral_geodesicCurvature_disk
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ x in Metric.closedBall c R, (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ).scalarCurvature x / 2
      ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ) +
      (∫ u in (0 : ℝ)..2 * π, geodesicCurvature (I := 𝓘(ℝ, ℂ)) (circleMap c R)
        (fun u ↦ -circleMap 0 1 u) u * ‖curveVelocity 𝓘(ℝ, ℂ) (circleMap c R) u‖) = 2 * π := by
  simp only [norm_curveVelocity_circleMap, abs_of_pos hR, geodesicCurvature_circleMap]
  simp [scalarCurvature_leviCivitaConnection_model_space, hR.ne']

/-- Reversing the conormal of the Euclidean disk changes the area-plus-boundary sum to
`-2π`. In particular, the outward conormal does not give the positive disk formula. -/
theorem integral_gaussianCurvature_add_integral_geodesicCurvature_disk_outward
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ x in Metric.closedBall c R, (leviCivitaConnection 𝓘(ℝ, ℂ) ℂ).scalarCurvature x / 2
      ∂riemannianVolume 𝓘(ℝ, ℂ) ℂ) +
      (∫ u in (0 : ℝ)..2 * π, geodesicCurvature (I := 𝓘(ℝ, ℂ)) (circleMap c R)
        (circleMap 0 1) u * ‖curveVelocity 𝓘(ℝ, ℂ) (circleMap c R) u‖) = -(2 * π) := by
  have hout (u : ℝ) : geodesicCurvature (I := 𝓘(ℝ, ℂ)) (circleMap c R) (circleMap 0 1) u =
      -R⁻¹ := by
    let n : (v : ℝ) → TangentSpace 𝓘(ℝ, ℂ) (circleMap c R v) := fun v ↦ -circleMap 0 1 v
    have heq : (fun v ↦ circleMap 0 1 v : (v : ℝ) → TangentSpace 𝓘(ℝ, ℂ) (circleMap c R v)) =
        -n := funext fun _ ↦ (neg_neg _).symm
    exact (congrArg (fun v ↦ geodesicCurvature (I := 𝓘(ℝ, ℂ)) (circleMap c R) v u) heq).trans
      ((geodesicCurvature_neg (I := 𝓘(ℝ, ℂ)) (circleMap c R) n u).trans
        (congrArg Neg.neg (geodesicCurvature_circleMap c R u)))
  simp only [norm_curveVelocity_circleMap, abs_of_pos hR, hout]
  simp [scalarCurvature_leviCivitaConnection_model_space, hR.ne']

end TauCeti.Manifold
