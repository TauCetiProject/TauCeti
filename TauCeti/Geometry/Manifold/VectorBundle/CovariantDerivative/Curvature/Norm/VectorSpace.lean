/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Curvature norm of a flat model space

The standard Riemannian metric of a finite-dimensional real inner product space has vanishing
curvature tensor, so its full curvature norm is zero.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- A finite-dimensional real inner product space has zero full curvature norm. -/
@[simp]
theorem riemannCurvatureNorm_leviCivitaConnection_model_space
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (p : V) :
    (leviCivitaConnection 𝓘(ℝ, V) V).riemannCurvatureNorm p = 0 := by
  apply (sq_eq_sq₀ (riemannCurvatureNorm_nonneg _ p) (le_refl (0 : ℝ))).mp
  rw [riemannCurvatureNorm_sq_eq_sum _ p (stdOrthonormalBasis ℝ _)]
  simp [curvatureTensor_leviCivitaConnection_model_space]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

/-- A bundled smooth metric agreeing with the standard metric of a finite-dimensional real
inner product space has zero full curvature norm. -/
theorem riemannCurvatureNorm_eq_zero_of_toRiemannianMetric_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (TangentSpace 𝓘(ℝ, F) : F → Type _))
    (hg : g.toRiemannianMetric = RiemannianBundle.g) (p : F) :
    g.riemannCurvatureNorm p = 0 := by
  rw [g.riemannCurvatureNorm_eq_of_toRiemannianMetric_eq hg]
  exact TauCeti.Manifold.riemannCurvatureNorm_leviCivitaConnection_model_space p

/-- The standard smooth metric of a finite-dimensional real inner product space has zero
full curvature norm. -/
@[simp]
theorem riemannCurvatureNorm_riemannianMetricVectorSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    ((riemannianMetricVectorSpace F).ofLE (m := ∞) le_top).riemannCurvatureNorm x = 0 :=
  riemannCurvatureNorm_eq_zero_of_toRiemannianMetric_eq _ (by
    rw [toRiemannianMetric_ofLE, TauCeti.toRiemannianMetric_riemannianMetricVectorSpace]) x

end Bundle.ContMDiffRiemannianMetric
