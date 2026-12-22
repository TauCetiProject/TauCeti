/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential

/-!
# Riemannian geodesics as geodesics of the Levi-Civita connection

The maximal geodesics and the exponential map of a connection on the tangent bundle are defined in
`CovariantDerivative.maximalGeodesic` and `CovariantDerivative.exp`. This file identifies the
maximal geodesics and the exponential map of a Riemannian manifold, together with their domains,
with those of its Levi-Civita connection, so that statements about either apply to the other.

## Main results

* `TauCeti.Manifold.geodesicInterval_eq_leviCivitaConnection` and
  `TauCeti.Manifold.maximalGeodesic_eq_leviCivitaConnection`: the maximal geodesics agree.
* `TauCeti.Manifold.expDomain_eq_leviCivitaConnection` and
  `TauCeti.Manifold.riemannianExp_eq_leviCivitaConnection`: the exponential maps agree.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The maximal interval of a Riemannian geodesic is that of the geodesic of the Levi-Civita
connection with the same initial data. -/
theorem geodesicInterval_eq_leviCivitaConnection (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = (leviCivitaConnection I M).geodesicInterval p v := by
  rw [← maximalIntegralCurveInterval_geodesicSpray, geodesicInterval_def,
    geodesicSpray_eq_leviCivitaConnection]

omit [I.Boundaryless] in
/-- **The maximal Riemannian geodesics are the maximal geodesics of the Levi-Civita
connection.** -/
theorem maximalGeodesic_eq_leviCivitaConnection (p : M) (v : TangentSpace I p) :
    maximalGeodesic I M p v = (leviCivitaConnection I M).maximalGeodesic p v := by
  funext t
  rw [maximalGeodesic_def, CovariantDerivative.maximalGeodesic_def,
    geodesicSpray_eq_leviCivitaConnection]

/-- The domain of the Riemannian exponential map is that of the exponential map of the Levi-Civita
connection. -/
theorem expDomain_eq_leviCivitaConnection (p : M) :
    expDomain I M p = (leviCivitaConnection I M).expDomain p := by
  ext v
  rw [mem_expDomain_iff, CovariantDerivative.mem_expDomain_iff,
    geodesicInterval_eq_leviCivitaConnection]

omit [I.Boundaryless] in
/-- **The Riemannian exponential map is the exponential map of the Levi-Civita connection.** -/
theorem riemannianExp_eq_leviCivitaConnection (p : M) :
    riemannianExp I M p = (leviCivitaConnection I M).exp p := by
  funext v
  rw [riemannianExp_def, exp_def, maximalGeodesic_eq_leviCivitaConnection]

end TauCeti.Manifold

end
