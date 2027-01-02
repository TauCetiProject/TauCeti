/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Change
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# The geodesic spray of a connection

The geodesic equation `u'' + Γ (u', u') = 0` of a connection `∇` on the tangent bundle is a
second-order equation on the manifold. It becomes a first-order equation on the tangent bundle for
the vector field

`S (x, v) = (v, -Γ_x (v, v))`

on `TM` called the **geodesic spray** of `∇`. This file constructs `S` for an arbitrary covariant
derivative on the tangent bundle, with no metric, torsion or regularity hypothesis, and identifies
its integral curves with the velocity lifts `t ↦ (γ t, γ' t)` of geodesics.

A vector field on a manifold assigns to a point a vector of the model space, read in the chart at
that point. The tangent-bundle chart at `z = (x, v)` reads the base direction in the extended chart
of `M` at `x` and the fibre direction in the tangent-bundle trivialization at `x`, over which `v` is
its own coordinate. So the displayed formula *is* the definition of
`CovariantDerivative.geodesicSpray`, with `Γ` the model-space Christoffel map
`TauCeti.Manifold.christoffelMap` in the trivialization at the base point of the argument. The
formula holds in every other tangent-bundle chart as well
(`CovariantDerivative.tangentCoordChange_geodesicSpray`): the derivative term in the tangent lift
cancels the inhomogeneous term in `TauCeti.Manifold.christoffelMap_coordChange`.

The geodesic spray of a Riemannian metric is the spray of its Levi-Civita connection,
`(leviCivitaConnection I M).geodesicSpray`. Like `CovariantDerivative.IsGeodesicOn`, the spray is
stated for a finite-dimensional model space, on which the Christoffel map is defined.

## Main definitions and results

* `CovariantDerivative.geodesicSpray`: **the geodesic spray of a connection**, a vector field on
  the tangent bundle, with `CovariantDerivative.geodesicSpray_apply` its formula in the preferred
  chart and `CovariantDerivative.tangentCoordChange_geodesicSpray` its formula in every
  overlapping tangent-bundle chart.
* `CovariantDerivative.geodesicSpray_eq_of_difference_apply_self`: only the symmetric part of the
  connection enters the spray.
* `CovariantDerivative.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: **the velocity lift of a
  `C²` curve, on a parameter set with unique derivatives, is an integral curve of the spray exactly
  when the curve is a geodesic.**
* `CovariantDerivative.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`: every integral curve of
  the spray, on a parameter set with unique derivatives, is the velocity lift of its projection.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
-/

public section

open Bundle Filter Module Set
open TauCeti.Manifold
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

variable (cov cov' : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-! ### The spray -/

/-- **The geodesic spray of a connection**: the vector field `(x, v) ↦ (v, -Γ_x (v, v))` on the
tangent bundle, where `Γ` is the model-space Christoffel map of `cov` in the tangent-bundle
trivialization at `x`. Both components are read in the tangent-bundle chart centred at the
argument, in which the base direction is read in the extended chart of `M` at `x` and the fibre
direction in the trivialization at `x`. -/
protected def geodesicSpray (z : TangentBundle I M) : TangentSpace I.tangent z :=
  (z.snd, -christoffelMap (finBasis ℝ E)
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd)

/-- **The chart formula for the geodesic spray.** -/
protected theorem geodesicSpray_apply (z : TangentBundle I M) :
    cov.geodesicSpray z =
      (z.snd, -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) z.proj).baseSet)) z.proj z.snd z.snd) :=
  (rfl)

/-- The geodesic spray vanishes on the zero section of the tangent bundle. -/
@[simp]
protected theorem geodesicSpray_zero (x : M) :
    cov.geodesicSpray (TotalSpace.mk' E x 0) = 0 := by
  rw [CovariantDerivative.geodesicSpray_apply]
  -- Reduce the projections of the displayed total-space point; they have no rewriting lemma.
  change (0, -christoffelMap (finBasis ℝ E)
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet)) x 0 0) = (0, 0)
  rw [map_zero]
  rw [neg_zero]
  rfl

variable {cov cov'} in
/-- **Only the symmetric part of a connection enters its spray.** Two connections whose difference
tensor vanishes on the diagonal, so that they differ by a skew-symmetric tensor, have the same
geodesic spray. -/
theorem geodesicSpray_eq_of_difference_apply_self
    (h : ∀ (x : M) (v : TangentSpace I x), cov.difference cov' x v v = 0) :
    cov.geodesicSpray = cov'.geodesicSpray := by
  funext ⟨x, v⟩
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have hd := symmL_christoffelMap_sub_christoffelMap (finBasis ℝ E) cov cov' hx v v
  rw [h] at hd
  have hz := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_symmL (R := ℝ) hx
    (christoffelMap (finBasis ℝ E) (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x v v -
      christoffelMap (finBasis ℝ E) (cov'.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x v v)
  rw [hd, map_zero, eq_comm, sub_eq_zero] at hz
  rw [CovariantDerivative.geodesicSpray_apply, CovariantDerivative.geodesicSpray_apply]
  exact congrArg (fun a : E ↦ ((v, -a) : E × E)) hz

/- **Chart independence of the spray formula.**  On the overlap of the preferred charts at `x`
and `x₀`, the tangent lift of the coordinate change sends the second-order vector
`(u, -Γˣ(u, u))` to `(A u, -Γˣ⁰(A u, A u))`.  Its vertical component is the derivative of
`y ↦ A_y u` in the base direction `u`, plus `A` applied to the old vertical component. -/
private theorem geodesicSpray_coordChange {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    let A := tangentCoordChange I x x₀ x
    let Γ := christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x
    let Γ₀ := christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x
    (A u, mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x u - A (Γ u u)) =
      (A u, -Γ₀ (A u) (A u)) := by
  dsimp only
  have h := christoffelMap_coordChange (finBasis ℝ E) hx₀ u u
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
    (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) x).baseSet))
  rw [h]
  simp only [neg_sub]

/-- **The geodesic spray has the same formula in every overlapping tangent-bundle chart.**
Transporting the value defined in the preferred chart at `(x, u)` to the chart based at `x₀`
sends `(v, -Γ(v, v))` to `(v₀, -Γ₀(v₀, v₀))`, where `v₀` is the fibre coordinate in the latter
chart. -/
protected theorem tangentCoordChange_geodesicSpray {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) :
    tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (cov.geodesicSpray (TotalSpace.mk' E x u)) =
      let v := tangentCoordChange I x x₀ x u
      (v, -christoffelMap (finBasis ℝ E)
        (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v v) := by
  rw [CovariantDerivative.geodesicSpray_apply]
  have hT := tangentCoordChange_tangent_apply (I := I) (M := M) hx₀ u
    (-christoffelMap (finBasis ℝ E)
      (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u)
  simp only [continuousLinearMapAt_trivializationAt_self] at hT
  -- Reduce the projections of the displayed total-space point so that the general tangent-chart
  -- formula applies; these projections have no separate rewriting lemma.
  change tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
      (TotalSpace.mk' E x u)
        (u, -christoffelMap (finBasis ℝ E)
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) x).baseSet)) x u u) = _
  rw [hT]
  simpa only [map_neg, ← sub_eq_add_neg] using
    geodesicSpray_coordChange cov hx₀ u

/-- **The geodesic equation as an integral-curve equation.** Let `γ` be a `C²` curve on a set of
parameters with unique derivatives. Its velocity lift solves the equation of the geodesic spray at a
parameter of the set exactly when its covariant acceleration vanishes there. -/
protected theorem hasMFDerivWithinAt_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I.tangent (curveVelocityLiftWithin I γ s) s t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (cov.geodesicSpray (curveVelocityLiftWithin I γ s t))) ↔
      accelerationWithin cov γ s t = 0 := by
  have hxbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  rw [CovariantDerivative.geodesicSpray_apply, curveVelocityLiftWithin_snd,
    curveVelocityLiftWithin_proj,
    accelerationWithin_eq_zero_iff cov γ hγd ht,
    derivWithin_extChartAt_comp_curve (hγd t ht).continuousWithinAt]
  -- the fibre reading of the velocity lift is the derivative of the chart reading of the curve
  have hsec : (fun r ↦ (trivializationAt E (TangentSpace I) (γ t)
      (curveVelocityLiftWithin I γ s r)).2) =ᶠ[𝓝[s] t]
      derivWithin (extChartAt I (γ t) ∘ γ) s := by
    filter_upwards [(hγd t ht).continuousWithinAt.preimage_mem_nhdsWithin
        ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds hxbase),
      sectionCoord_curveVelocityWithin_eventuallyEq γ hγd ht hxbase] with r hr hr'
    rw [← hr', curveVelocityLiftWithin_apply, sectionCoord_apply]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hr _).symm
  have hcont := ContMDiffOn.continuousOn_curveVelocityLiftWithin (hγ.of_le one_le_two)
    hs.uniqueMDiffOn t ht
  refine ((hasMFDerivWithinAt_totalSpace_curve_iff (F := E)
    (V := fun x : M ↦ TangentSpace I x)).trans (and_iff_right hcont)).trans ?_
  simp only [curveVelocityLiftWithin_proj]
  refine (and_iff_right (hasDerivWithinAt_extChartAt_comp_curve
    (hasMFDerivWithinAt_curveVelocityWithin (hγd t ht)))).trans <|
    (hsec.hasDerivWithinAt_iff_of_mem ht).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h.derivWithin (hs t ht), neg_add_cancel]
  · rw [← eq_neg_of_add_eq_zero_left h]
    exact hasDerivWithinAt_derivWithin_extChartAt_comp_curve (hγ t ht) hs ht

/-- **Geodesics are the base curves of the spray.**  The velocity lift of a `C²` curve is an
integral curve of the geodesic spray on a parameter set with unique derivatives exactly when the
curve is a geodesic there. -/
protected theorem isMIntegralCurveOn_curveVelocityLiftWithin_iff
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) :
    IsMIntegralCurveOn (curveVelocityLiftWithin I γ s) cov.geodesicSpray s ↔
      cov.IsGeodesicOn γ s := by
  refine ⟨fun h ↦ ⟨hs, hγ, fun r hr ↦
      (cov.hasMFDerivWithinAt_curveVelocityLiftWithin_iff hs hγ hr).1 (h r hr)⟩, fun h r hr ↦ ?_⟩
  exact (cov.hasMFDerivWithinAt_curveVelocityLiftWithin_iff hs hγ hr).2
    (h.accelerationWithin_eq_zero r hr)

/-- **An integral curve of the spray is a velocity lift.**  At a parameter at which the parameter
set has unique derivatives, an integral curve of the geodesic spray is the velocity lift of the
curve it lies over. -/
protected theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn {z : ℝ → TangentBundle I M}
    (hs : UniqueDiffWithinAt ℝ s t) (h : IsMIntegralCurveOn z cov.geodesicSpray s)
    (ht : t ∈ s) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t :=
  eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt hs (h t ht) <| by
    rw [Bundle.mfderiv_proj, CovariantDerivative.geodesicSpray_apply]
    rfl

/-- The all-time case of `CovariantDerivative.isMIntegralCurveOn_curveVelocityLiftWithin_iff`: the
velocity lift of a `C²` curve `γ : ℝ → M` is an integral curve of the spray exactly when `γ` is a
geodesic. -/
protected theorem isMIntegralCurve_curveVelocityLift_iff (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) :
    IsMIntegralCurve (curveVelocityLift I γ) cov.geodesicSpray ↔ cov.IsGeodesicOn γ univ := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← curveVelocityLiftWithin_univ]
  exact cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff uniqueDiffOn_univ
    (contMDiffOn_univ.2 hγ)

end CovariantDerivative

end
