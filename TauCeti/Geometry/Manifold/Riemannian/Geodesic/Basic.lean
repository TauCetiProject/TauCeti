/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Geodesics of a Riemannian manifold

A curve in a Riemannian manifold is a geodesic when its velocity is parallel along it: its
covariant acceleration `D_t γ'`, taken for the Levi-Civita connection of the manifold's Riemannian
bundle instance, vanishes.  This file introduces that predicate, carrying the parameter set on
which it is asserted, and identifies it with the classical second-order geodesic ODE in a chart.

The covariant acceleration is `CovariantDerivative.accelerationWithin`, the along-curve derivative
`CovariantDerivative.alongCurveWithin` of the velocity field.

The predicate is stated *within* a parameter set `s`, so that a geodesic segment on a closed
interval and an all-time geodesic are the same notion at two values of `s`; the all-time
predicate is the `s = Set.univ` case.  Both the velocity `TauCeti.Manifold.curveVelocityWithin`
and its derivative along the curve are then read within `s`, and the predicate carries
`UniqueDiffOn ℝ s` — satisfied by the nondegenerate intervals and by `Set.univ` which the theory
uses — because that is the hypothesis under which a derivative within
`s` is determined by the curve.  Together with the `C²` regularity it is the hypothesis under
which the equation is read as one between honest derivatives.  In particular,
`TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve` witnesses the second
derivative occurring in the chart equation.

Reading the curve in the extended chart centred at the current point turns the definition into
the second-order equation

`u'' + Γ_{γ t} (u', u') = 0`,

where `u = extChartAt I (γ t) ∘ γ` and `Γ` is the model-space Christoffel map of the Levi-Civita
connection.  That is `TauCeti.Manifold.isGeodesicCurveOn_iff_chart`.  Chart-reading the curve at
its *current* point, rather than in one fixed chart, is what makes this a statement about the
whole parameter set at once.  The bridge lemma doing the work,
`CovariantDerivative.accelerationWithin_eq_zero_iff`, holds for an arbitrary connection and lives
with the rest of the acceleration API in
`TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Acceleration.lean`.

## Main definitions and results

* `TauCeti.Manifold.IsGeodesicCurveOn`: the geodesic equation on a parameter set, and
  `TauCeti.Manifold.IsGeodesicCurve` its all-time case, related by
  `TauCeti.Manifold.isGeodesicCurveOn_univ` and unfolded by
  `TauCeti.Manifold.isGeodesicCurve_iff`.
* `TauCeti.Manifold.isGeodesicCurveOn_iff_isGeodesicOn`: these are the geodesics, in the sense of
  `CovariantDerivative.IsGeodesicOn`, of the Levi-Civita connection; the connection-level results
  of `TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Geodesic.lean`
  specialize to them through it.
* `TauCeti.Manifold.IsGeodesicCurveOn.eq_of_curveVelocityWithin_eq_zero`: if the velocity
  vanishes once on a preconnected parameter set, the geodesic is constant there.
* `TauCeti.Manifold.IsGeodesicCurveOnFrom`: a geodesic together with its initial data, the point
  and velocity at parameter `0`, read off by `TauCeti.Manifold.IsGeodesicCurveOnFrom.base_eq` and
  `TauCeti.Manifold.IsGeodesicCurveOnFrom.velocity_eq`, with
  `TauCeti.Manifold.IsGeodesicCurveOnFrom.hasMFDerivWithinAt_zero` the derivative at `0` within
  the parameter set and `TauCeti.Manifold.IsGeodesicCurveOnFrom.hasMFDerivAt_zero` the
  unrestricted one.
* `TauCeti.Manifold.isGeodesicCurveOn_iff_chart`: **the geodesic equation in a chart**, the
  second-order ODE `u'' + Γ (u', u') = 0`.
* `TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve`: the second
  within-derivative in that ODE is the derivative of the first one, rather than a junk value.
* `TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen`: on an open parameter set the equation is
  the unrestricted one.
* `TauCeti.Manifold.isGeodesicCurveOn_const`: a constant curve is a geodesic.
* `TauCeti.Manifold.IsGeodesicCurveOn.alongCurveWithin_smul_curveVelocityWithin`: the covariant
  derivative of `f γ'` along a geodesic is `f' γ'`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Ch. 4.
-/

public section

open Bundle CovariantDerivative Set
open scoped Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

/-! ### The geodesic equation -/

variable (I γ s) in
/-- **A geodesic on a parameter set**: a `C²` curve whose covariant acceleration within `s`, taken
for the Levi-Civita connection of the ambient Riemannian bundle instance, vanishes.

The covariant acceleration is `CovariantDerivative.accelerationWithin`, the derivative along the
curve of the velocity `TauCeti.Manifold.curveVelocityWithin`, both taken within `s`. -/
structure IsGeodesicCurveOn : Prop where
  /-- The parameter set has unique derivatives.  Without this the derivatives within `s` are not
  determined by the curve, and the geodesic equation below does not say what it should. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- A geodesic is `C²` on its parameter set, so the two derivatives in its chart equation are
  genuine within-derivatives. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- **The geodesic equation**: the covariant acceleration vanishes at every parameter of `s`. -/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = 0

variable (I γ) in
/-- **A geodesic**, defined at every real parameter.  This is the `s = Set.univ` case of
`TauCeti.Manifold.IsGeodesicCurveOn`. -/
def IsGeodesicCurve : Prop := IsGeodesicCurveOn I γ univ

/-- Asserting the geodesic equation on the whole parameter space gives the all-time predicate. -/
theorem isGeodesicCurveOn_univ : IsGeodesicCurveOn I γ univ ↔ IsGeodesicCurve I γ := Iff.rfl

/-- **Riemannian geodesics are the geodesics of the Levi-Civita connection**: a curve is a
geodesic of the Riemannian manifold on a parameter set exactly when it is a geodesic there, in the
sense of `CovariantDerivative.IsGeodesicOn`, of the Levi-Civita connection of the Riemannian
bundle instance. -/
theorem isGeodesicCurveOn_iff_isGeodesicOn :
    IsGeodesicCurveOn I γ s ↔ (leviCivitaConnection I M).IsGeodesicOn γ s :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- An all-time geodesic is twice continuously differentiable. -/
theorem IsGeodesicCurve.contMDiff (h : IsGeodesicCurve I γ) : ContMDiff 𝓘(ℝ) I 2 γ :=
  contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr h).contMDiffOn

/-- The covariant acceleration of an all-time geodesic vanishes. -/
theorem IsGeodesicCurve.acceleration_eq_zero (h : IsGeodesicCurve I γ) (t : ℝ) :
    acceleration (leviCivitaConnection I M) γ t = 0 := by
  simpa only [accelerationWithin_univ] using
    (isGeodesicCurveOn_univ.mpr h).accelerationWithin_eq_zero t (mem_univ t)

/-- A geodesic is differentiable on its parameter set. -/
theorem IsGeodesicCurveOn.mdifferentiableOn (h : IsGeodesicCurveOn I γ s) :
    MDifferentiableOn 𝓘(ℝ, ℝ) I γ s :=
  h.contMDiffOn.mdifferentiableOn (by norm_num)

/-- A geodesic is continuous on its parameter set. -/
theorem IsGeodesicCurveOn.continuousOn (h : IsGeodesicCurveOn I γ s) : ContinuousOn γ s :=
  h.contMDiffOn.continuousOn

variable (I γ s) in
/-- **A geodesic with prescribed initial data**: a geodesic on a parameter set containing `0`
which starts at `p` with velocity `v`.  The two pieces of initial data are packaged as a single
equality of points of the tangent bundle, which avoids transporting `v` along `γ 0 = p` and is
the form in which the geodesic flow on `TM` will consume them. -/
structure IsGeodesicCurveOnFrom (p : M) (v : TangentSpace I p) : Prop where
  /-- The curve is a geodesic on `s`. -/
  isGeodesicCurveOn : IsGeodesicCurveOn I γ s
  /-- The initial parameter belongs to the parameter set. -/
  zero_mem : (0 : ℝ) ∈ s
  /-- The curve leaves `p` with velocity `v`. -/
  initial_eq :
    TotalSpace.mk' E (γ 0) (curveVelocityWithin I γ s 0) = TotalSpace.mk' E p v

variable {p : M} {v : TangentSpace I p}

/-- A geodesic with initial data starts at the prescribed point. -/
theorem IsGeodesicCurveOnFrom.base_eq (h : IsGeodesicCurveOnFrom I γ s p v) : γ 0 = p :=
  congrArg TotalSpace.proj h.initial_eq

/-- A geodesic with initial data leaves with the prescribed velocity.  The equality is
heterogeneous because the two sides live in the tangent spaces at `γ 0` and at `p`. -/
theorem IsGeodesicCurveOnFrom.velocity_heq (h : IsGeodesicCurveOnFrom I γ s p v) :
    HEq (curveVelocityWithin I γ s 0) v :=
  (TotalSpace.ext_iff.mp h.initial_eq).2

/-- A geodesic with initial data leaves with the prescribed velocity, transported to
`TangentSpace I p` along `TauCeti.Manifold.IsGeodesicCurveOnFrom.base_eq`. -/
theorem IsGeodesicCurveOnFrom.velocity_eq (h : IsGeodesicCurveOnFrom I γ s p v) :
    cast (congrArg (TangentSpace I) h.base_eq) (curveVelocityWithin I γ s 0) = v :=
  eq_of_heq ((cast_heq _ _).trans h.velocity_heq)

/-- A geodesic with initial data `(p, v)` has velocity `v` at `0` within its parameter set. -/
theorem IsGeodesicCurveOnFrom.hasMFDerivWithinAt_zero (h : IsGeodesicCurveOnFrom I γ s p v) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hp := h.base_eq
  subst p
  have hvel := hasMFDerivWithinAt_curveVelocityWithin
    (h.isGeodesicCurveOn.mdifferentiableOn 0 h.zero_mem)
  have hv : curveVelocityWithin I γ s 0 = v := by
    simpa using h.velocity_eq
  rwa [hv] at hvel

/-- A geodesic with initial data `(p, v)` on a neighbourhood of `0` has `v` as its unrestricted
velocity at `0`. -/
theorem IsGeodesicCurveOnFrom.hasMFDerivAt_zero (h : IsGeodesicCurveOnFrom I γ s p v)
    (hs : s ∈ 𝓝 (0 : ℝ)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
  h.hasMFDerivWithinAt_zero.hasMFDerivAt hs

/-- A geodesic on a parameter set containing `0` is a geodesic with the initial data it has
there. -/
theorem IsGeodesicCurveOn.isGeodesicCurveOnFrom (h : IsGeodesicCurveOn I γ s) (h0 : (0 : ℝ) ∈ s) :
    IsGeodesicCurveOnFrom I γ s (γ 0) (curveVelocityWithin I γ s 0) :=
  ⟨h, h0, rfl⟩

/-! ### The geodesic equation in a chart -/

/-- **The geodesic equation in a chart.**  A `C²` curve is a geodesic on a parameter set with
unique derivatives exactly when, at every parameter of that set, the curve read in the extended
chart centred at the *current* point solves `u'' + Γ (u', u') = 0`, with `Γ` the model-space
Christoffel map of the Levi-Civita connection in the tangent-bundle trivialization there. -/
theorem isGeodesicCurveOn_iff_chart (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r +
        christoffelMap (Module.finBasis ℝ E)
          ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r) = 0 := by
  rw [isGeodesicCurveOn_iff_isGeodesicOn]
  exact isGeodesicOn_iff_chart hs

/-- Being a geodesic on a parameter set depends only on the values of the curve on that set. -/
theorem IsGeodesicCurveOn.congr {γ' : ℝ → M} (h : IsGeodesicCurveOn I γ s) (hγ : EqOn γ' γ s) :
    IsGeodesicCurveOn I γ' s :=
  isGeodesicCurveOn_iff_isGeodesicOn.2 ((isGeodesicCurveOn_iff_isGeodesicOn.1 h).congr hγ)

/-- A geodesic with prescribed initial data depends only on the values of the curve on its
parameter set. -/
theorem IsGeodesicCurveOnFrom.congr {γ' : ℝ → M} (h : IsGeodesicCurveOnFrom I γ s p v)
    (hγ : EqOn γ' γ s) : IsGeodesicCurveOnFrom I γ' s p v := by
  refine ⟨h.isGeodesicCurveOn.congr hγ, h.zero_mem, Eq.trans ?_ h.initial_eq⟩
  simpa only [curveVelocityLiftWithin_apply] using
    hγ.eventuallyEq_nhdsWithin.curveVelocityLiftWithin_eq (I := I) (hγ h.zero_mem)

/-! ### Open parameter sets -/

/-- On an open parameter set, the geodesic equation is the unrestricted one. -/
theorem isGeodesicCurveOn_iff_of_isOpen (hs : IsOpen s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
      ∀ r ∈ s, acceleration (leviCivitaConnection I M) γ r = 0 := by
  rw [isGeodesicCurveOn_iff_isGeodesicOn]
  exact isGeodesicOn_iff_of_isOpen hs

/-- The all-time geodesic equation, spelled out. -/
theorem isGeodesicCurve_iff :
    IsGeodesicCurve I γ ↔ ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧
      ∀ t : ℝ, acceleration (leviCivitaConnection I M) γ t = 0 := by
  rw [← isGeodesicCurveOn_univ, isGeodesicCurveOn_iff_of_isOpen isOpen_univ, contMDiffOn_univ]
  simp

/-- A parallel field along a geodesic agrees with its velocity on a preconnected parameter
set if they agree at one parameter. Only differentiability of the field's coordinates is needed. -/
theorem IsGeodesicCurveOn.eq_curveVelocityWithin_of_alongCurveWithin_eq_zero
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s)
    {P : ∀ t, TangentSpace I (γ t)}
    (hP : ∀ u ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ P (γ u)) s u)
    (hP₀ : ∀ u ∈ s, alongCurveWithin (leviCivitaConnection I M) γ P s u = 0)
    {τ t : ℝ} (hτ : τ ∈ s) (ht : t ∈ s)
    (hPτ : P τ = curveVelocityWithin I γ s τ) : P t = curveVelocityWithin I γ s t :=
  (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurveWithin_eq_zero hs
    hγ.mdifferentiableOn hP
    (fun u hu ↦ differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn
      hγ.contMDiffOn hu (by simp))
    hP₀ (fun u hu ↦ by rw [← accelerationWithin_def]; exact hγ.accelerationWithin_eq_zero u hu)
    hτ ht hPτ

/-! ### Constant curves -/

/-- On a preconnected set a geodesic with zero velocity at one parameter is constant.
Its velocity and the zero field are parallel, so they agree throughout the interval. -/
theorem IsGeodesicCurveOn.eq_of_curveVelocityWithin_eq_zero
    (hγ : IsGeodesicCurveOn I γ s) (hc : IsPreconnected s)
    {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) (hzero : curveVelocityWithin I γ s a = 0) :
    γ t = γ a := by
  refine hc.apply_eq_of_hasMFDerivWithinAt_zero (I := I) isOpen_univ hγ.continuousOn
    (fun u hu _ ↦ ?_) ha (mem_univ _) ht
  have h := hγ.eq_curveVelocityWithin_of_alongCurveWithin_eq_zero
    (P := fun _ ↦ 0) hc
    (fun _ _ ↦ by simp only [sectionCoord_fun_zero]; exact differentiableWithinAt_const _)
    (fun _ _ ↦ alongCurveWithin_zero _ _ _ _) ha hu hzero.symm
  have hd := hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn u hu)
  rw [← h, ContinuousLinearMap.smulRight_zero] at hd
  exact hd

/-- **A constant curve is a geodesic.**  Its covariant acceleration vanishes. -/
theorem isGeodesicCurveOn_const (hs : UniqueDiffOn ℝ s) (x : M) :
    IsGeodesicCurveOn I (fun _ : ℝ ↦ x) s :=
  isGeodesicCurveOn_iff_isGeodesicOn.2 (isGeodesicOn_const _ hs x)

/-- A constant curve is an all-time geodesic. -/
theorem isGeodesicCurve_const (x : M) : IsGeodesicCurve I (fun _ : ℝ ↦ x) :=
  isGeodesicCurveOn_const uniqueDiffOn_univ x

/-! ### Scalar multiples of the velocity -/

/-- The covariant derivative of a scalar multiple of the velocity of a geodesic is the derivative
of the scalar times the velocity, since the velocity field of a geodesic is parallel. -/
theorem IsGeodesicCurveOn.alongCurveWithin_smul_curveVelocityWithin
    (h : IsGeodesicCurveOn I γ s) {f : ℝ → ℝ} (ht : t ∈ s)
    (hf : DifferentiableWithinAt ℝ f s t) :
    alongCurveWithin (leviCivitaConnection I M) γ
        (fun r ↦ f r • curveVelocityWithin I γ s r) s t =
      derivWithin f s t • curveVelocityWithin I γ s t :=
  (isGeodesicCurveOn_iff_isGeodesicOn.1 h).alongCurveWithin_smul_curveVelocityWithin ht hf

end TauCeti.Manifold

end
