/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Spray

/-!
# The geodesic spray

The geodesic equation `u'' + Γ (u', u') = 0` is a second-order equation on the manifold; as usual
it becomes a first-order equation on the tangent bundle, for the vector field

`S (x, v) = (v, -Γ_x (v, v))`

on `TM` called the **geodesic spray**.  The spray of an arbitrary connection on the tangent bundle
is `CovariantDerivative.geodesicSpray`.  This file specializes it to the Levi-Civita connection of
the ambient Riemannian bundle instance, identifies velocity lifts of `C²` geodesics with integral
curves of `S`, and shows that every integral curve is a velocity lift.

The displayed formula is the value of `S` in the tangent-bundle chart centred at `(x, v)`
(`TauCeti.Manifold.geodesicSpray_apply`), with `Γ` the model-space Christoffel map
`TauCeti.Manifold.christoffelMap` of the Levi-Civita connection in the trivialization at `x`, and
it holds in every overlapping tangent-bundle chart
(`TauCeti.Manifold.tangentCoordChange_geodesicSpray`).  That this formula solves the intended
problem is the content of
`TauCeti.Manifold.isMIntegralCurveOn_curveVelocityLiftWithin_iff` and
`TauCeti.Manifold.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`: on a parameter set with
unique derivatives, velocity lifts of `C²` geodesics are integral curves of `S`, while arbitrary
integral curves of `S` are velocity lifts of their projected curves:

`t ↦ (γ t, γ' t) : ℝ → TM`

The velocity lift of a `C²` curve is an integral curve of `S` exactly when the curve is a
geodesic, and every integral curve of `S` is the velocity lift of its projection. The regularity
of that projection, and hence its geodesic equation without a separate `C²` assumption, is
established in `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness`.

## Main definitions and results

* `TauCeti.Manifold.geodesicSpray`: **the geodesic spray** of the ambient Riemannian bundle
  instance, a vector field on the tangent bundle, with `TauCeti.Manifold.geodesicSpray_apply` its
  preferred-chart formula and `TauCeti.Manifold.tangentCoordChange_geodesicSpray` its formula in
  every overlapping tangent-bundle chart.
* `TauCeti.Manifold.geodesicSpray_eq_leviCivitaConnection`: it is the spray of the Levi-Civita
  connection in the sense of `CovariantDerivative.geodesicSpray`.
* `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityLiftWithin_iff`: at one parameter, the
  velocity lift of a `C²` curve solves the spray equation exactly when the covariant derivative of
  the velocity along the curve vanishes.
* `TauCeti.Manifold.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: **the velocity lift of a `C²`
  curve is an integral curve of the geodesic spray exactly when the curve is a geodesic**, with
  `TauCeti.Manifold.isMIntegralCurve_curveVelocityLift_iff` its all-time case.
* `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`: **an integral curve of the
  geodesic spray is a velocity lift**.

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
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

/-! ### The spray -/

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The geodesic spray** of the ambient Riemannian bundle instance: the vector field
`(x, v) ↦ (v, -Γ_x (v, v))` on the tangent bundle, where `Γ` is the model-space Christoffel map of
the Levi-Civita connection in the tangent-bundle trivialization at `x`.  Both components are read
in the tangent-bundle chart centred at the argument, in which the base direction is read in the
extended chart of `M` at `x` and the fibre direction in the trivialization at `x`. -/
def geodesicSpray (z : TangentBundle I M) : TangentSpace I.tangent z :=
  (leviCivitaConnection I M).geodesicSpray z

/-- **The Riemannian geodesic spray is the spray of the Levi-Civita connection**, in the sense of
`CovariantDerivative.geodesicSpray`. -/
theorem geodesicSpray_eq_leviCivitaConnection :
    geodesicSpray I M = (leviCivitaConnection I M).geodesicSpray :=
  (rfl)

/-- **The chart formula for the geodesic spray**, in the preferred chart at the argument. -/
theorem geodesicSpray_apply (z : TangentBundle I M) :
    geodesicSpray I M z =
      (z.snd, -christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :=
  CovariantDerivative.geodesicSpray_apply _ z

/-- The geodesic spray vanishes on the zero section of the tangent bundle. -/
@[simp]
theorem geodesicSpray_zero (x : M) :
    geodesicSpray I M (TotalSpace.mk' E x 0) = 0 :=
  CovariantDerivative.geodesicSpray_zero _ x

/-- **The geodesic spray has the same formula in every overlapping tangent-bundle chart.**
Transporting the value defined in the preferred chart at `(x, u)` to the chart based at `x₀`
sends `(v, -Γ(v, v))` to `(v₀, -Γ₀(v₀, v₀))`, where `v₀` is the fibre coordinate in the latter
chart. -/
theorem tangentCoordChange_geodesicSpray {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (geodesicSpray I M (TotalSpace.mk' E x u)) =
      let v := tangentCoordChange I x x₀ x u
      (v, -christoffelMap (finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v v) :=
  CovariantDerivative.tangentCoordChange_geodesicSpray _ hx₀ u

/-- **The geodesic equation as an integral-curve equation.**  The velocity lift of a `C²` curve
solves the equation of the geodesic spray at a parameter of its set exactly when its covariant
acceleration vanishes there. -/
theorem hasMFDerivWithinAt_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent (curveVelocityLiftWithin I γ s) s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (geodesicSpray I M (curveVelocityLiftWithin I γ s t))) ↔
      accelerationWithin (leviCivitaConnection I M) γ s t = 0 :=
  CovariantDerivative.hasMFDerivWithinAt_curveVelocityLiftWithin_iff _ hs hγ ht

/-- **Geodesics are the base curves of the spray.**  The velocity lift of a `C²` curve is an
integral curve of the geodesic spray on a parameter set with unique derivatives exactly when the
curve is a geodesic there. -/
theorem isMIntegralCurveOn_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s) (geodesicSpray I M) s ↔
      IsGeodesicCurveOn I γ s := by
  rw [isGeodesicCurveOn_iff_isGeodesicOn]
  exact CovariantDerivative.isMIntegralCurveOn_curveVelocityLiftWithin_iff _ hs hγ

/-- **An integral curve of the spray is a velocity lift.**  At a parameter at which the parameter
set has unique derivatives, an integral curve of the geodesic spray is the velocity lift of the
curve it lies over. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn {z : ℝ → TangentBundle I M}
    (hs : UniqueDiffWithinAt ℝ s t) (h : IsMIntegralCurveOn z (geodesicSpray I M) s)
    (ht : t ∈ s) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t :=
  CovariantDerivative.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn _ hs h ht

/-! ### All-time geodesics and the spray -/

/-- The all-time case of `TauCeti.Manifold.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: the
velocity lift of a `C²` curve is an integral curve of the geodesic spray exactly when the curve is
an all-time geodesic. -/
theorem isMIntegralCurve_curveVelocityLift_iff (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) :
    IsMIntegralCurve (curveVelocityLift I γ) (geodesicSpray I M) ↔ IsGeodesicCurve I γ := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← isGeodesicCurveOn_univ]
  rw [← curveVelocityLiftWithin_univ]
  exact isMIntegralCurveOn_curveVelocityLiftWithin_iff uniqueDiffOn_univ
    (contMDiffOn_univ.2 hγ)

end TauCeti.Manifold

end
