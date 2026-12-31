/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat

/-!
# Euclidean space is flat

A finite-dimensional real inner-product space `F`, with its standard Riemannian metric, has
vanishing curvature: its Levi-Civita connection is the ordinary Fréchet derivative, so constant
vector fields are parallel, and evaluating the curvature operator on constant fields gives `0`.
Consequently the Ricci tensor and the scalar curvature of the Euclidean metric vanish too.

This is the flat model of every curvature computation: for instance, on Euclidean space the
conformal Laplacian `aₙ Δ⁺ + Scal` of the Yamabe problem reduces to `aₙ Δ⁺`.

## Main results

* `TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space`: the curvature tensor of
  the Euclidean metric vanishes.
* `TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space` and
  `TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space`: so do its Ricci tensor and
  scalar curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (flat metrics and the curvature of Euclidean space).
-/

public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Euclidean space is flat**: the curvature tensor of the standard Riemannian metric on a
finite-dimensional real inner-product space vanishes. -/
@[simp]
theorem curvatureTensor_leviCivitaConnection_model_space (x : F) :
    (leviCivitaConnection (modelWithCornersSelf ℝ F) F).curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_eq_fderiv
    (fun _ _ v hV ↦ leviCivitaConnection_eq_fderiv_model_space hV v) x

/-- The Ricci tensor of the standard Riemannian metric on a finite-dimensional real
inner-product space vanishes. -/
theorem ricciTensor_leviCivitaConnection_model_space (x : F) :
    (leviCivitaConnection (modelWithCornersSelf ℝ F) F).ricciTensor x = 0 :=
  ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_leviCivitaConnection_model_space x)

/-- The scalar curvature of the standard Riemannian metric on a finite-dimensional real
inner-product space vanishes. -/
@[simp]
theorem scalarCurvature_leviCivitaConnection_model_space (x : F) :
    (leviCivitaConnection (modelWithCornersSelf ℝ F) F).scalarCurvature x = 0 :=
  scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_leviCivitaConnection_model_space x)

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The standard metric on a finite-dimensional real inner product space is flat. -/
theorem isConstantCurvatureTensor_riemannianMetricVectorSpace_ofLE (h : (∞ : ℕ∞ω) ≤ ω) :
    ((riemannianMetricVectorSpace F).ofLE h).IsConstantCurvatureTensor 0 := by
  have hg : RiemannianBundle.g = ((riemannianMetricVectorSpace F).ofLE h).toRiemannianMetric := by
    rw [toRiemannianMetric_ofLE, TauCeti.toRiemannianMetric_riemannianMetricVectorSpace]
  rw [isConstantCurvatureTensor_iff_of_riemannianBundle_eq hg]
  intro x u v w
  rw [zero_smul, TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- The standard Riemannian metric, viewed as a smooth metric, has zero scalar curvature. -/
@[simp]
theorem scalarCurvature_riemannianMetricVectorSpace_ofLE (h : (∞ : ℕ∞ω) ≤ ω) (x : F) :
    ((riemannianMetricVectorSpace F).ofLE h).scalarCurvature x = 0 := by
  rw [scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
    (toRiemannianMetric_ofLE _ _).symm,
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space]

end Bundle.ContMDiffRiemannianMetric
