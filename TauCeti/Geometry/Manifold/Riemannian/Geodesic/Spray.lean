/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Spray

/-!
# The geodesic spray of a Riemannian metric

The geodesic equation `u'' + Γ (u', u') = 0` is a second-order equation on the manifold; as usual
it becomes a first-order equation on the tangent bundle, for the vector field

`S (x, v) = (v, -Γ_x (v, v))`

on `TM` called the **geodesic spray**.  It is defined for an arbitrary connection on the tangent
bundle, as `CovariantDerivative.geodesicSpray`, and the spray of a Riemannian metric is that of its
Levi-Civita connection, `(leviCivitaConnection I M).geodesicSpray`.  The chart formulas and the
fact that every integral curve is a velocity lift hold for every connection, and are in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Spray`.  This file relates
the spray to the geodesics `TauCeti.Manifold.IsGeodesicCurveOn` of the metric: the velocity lift

`t ↦ (γ t, γ' t) : ℝ → TM`

of a `C²` curve is an integral curve of `S` exactly when the curve is a geodesic.  The regularity
of the projection of an integral curve, and hence its geodesic equation without a separate `C²`
assumption, is established in `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness`.

## Main results

* `TauCeti.Manifold.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: **the velocity lift of a `C²`
  curve is an integral curve of the geodesic spray exactly when the curve is a geodesic**, with
  `TauCeti.Manifold.isMIntegralCurve_curveVelocityLift_iff` its all-time case.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Ch. 4.
-/

public section

open Bundle CovariantDerivative Filter Module Set
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {s : Set ℝ}

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Geodesics are the base curves of the spray.**  The velocity lift of a `C²` curve is an
integral curve of the geodesic spray on a parameter set with unique derivatives exactly when the
curve is a geodesic there. -/
theorem isMIntegralCurveOn_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s) (leviCivitaConnection I M).geodesicSpray s ↔
      IsGeodesicCurveOn I γ s := by
  rw [isGeodesicCurveOn_iff_isGeodesicOn]
  exact CovariantDerivative.isMIntegralCurveOn_curveVelocityLiftWithin_iff _ hs hγ

/-! ### All-time geodesics and the spray -/

/-- The all-time case of `TauCeti.Manifold.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: the
velocity lift of a `C²` curve is an integral curve of the geodesic spray exactly when the curve is
an all-time geodesic. -/
theorem isMIntegralCurve_curveVelocityLift_iff (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) :
    IsMIntegralCurve (curveVelocityLift I γ) (leviCivitaConnection I M).geodesicSpray ↔
      IsGeodesicCurve I γ := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← isGeodesicCurveOn_univ]
  rw [← curveVelocityLiftWithin_univ]
  exact isMIntegralCurveOn_curveVelocityLiftWithin_iff uniqueDiffOn_univ
    (contMDiffOn_univ.2 hγ)

end TauCeti.Manifold

end
