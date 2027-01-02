/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.InitialData.Umbilic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Model initial data sets

Three solutions of the vacuum constraint equations, written intrinsically, without the spacetimes
which contain them.

* Flat space `(ℝⁿ, e, 0)`, the slice `{t = 0}` of Minkowski space, is vacuum.
* Hyperbolic space `(ℍⁿ, g, g)`, the unit hyperboloid `{t² - |x|² = 1, t > 0}` of Minkowski space,
  is vacuum: `Scal + n² - n = 0`. It is not time-symmetric, and its mean curvature is `n`. The
  metric is the one of `TauCeti.Manifold.hyperboloidGraphMetric`.
* The round unit sphere `(Sⁿ, g, 0)`, the totally geodesic slice of de Sitter space of radius `1`,
  solves the vacuum constraint equations with cosmological constant `n (n - 1) / 2`.

## Main results

* `TauCeti.InitialDataSet.isVacuum_umbilic_riemannianMetricVectorSpace`.
* `TauCeti.InitialDataSet.isVacuum_umbilic_hyperboloidGraphMetric`.
* `TauCeti.InitialDataSet.isVacuum_umbilic_sphereRoundMetric`.
-/

public section

open Bundle Module TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.InitialDataSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flat space `(ℝⁿ, e, 0)` is a vacuum initial data set. -/
theorem isVacuum_umbilic_riemannianMetricVectorSpace [FiniteDimensional ℝ E] :
    (umbilic ((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top) 0).IsVacuum 0 := by
  simpa using isVacuum_umbilic_of_isConstantCurvatureTensor _ 0
    (ContMDiffRiemannianMetric.isConstantCurvatureTensor_riemannianMetricVectorSpace_ofLE
      (F := E) le_top)

/-- Hyperbolic space `(ℍⁿ, g, g)`, in the coordinates of the unit hyperboloid as a graph, is a
vacuum initial data set. -/
theorem isVacuum_umbilic_hyperboloidGraphMetric [FiniteDimensional ℝ E] :
    (umbilic (hyperboloidGraphMetric E) 1).IsVacuum 0 :=
  isVacuum_umbilic_one_of_isConstantCurvatureTensor_neg_one _
    isConstantCurvatureTensor_hyperboloidGraphMetric

/-- The round unit sphere `(Sⁿ, g, 0)` solves the vacuum constraint equations with cosmological
constant `n (n - 1) / 2`. -/
theorem isVacuum_umbilic_sphereRoundMetric {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    (umbilic ((sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top) 0).IsVacuum
      (n * (n - 1) / 2) := by
  simpa using isVacuum_umbilic_of_isConstantCurvatureTensor _ 0
    (isConstantCurvatureTensor_sphereRoundMetric_ofLE (E := E) (n := n))

end TauCeti.InitialDataSet
