/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Moebius.Sections
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The flat metric connection on the Möbius line

The two standard Möbius trivializations are isometric for the fibre metric. A metric-compatible
connection annihilates their unit sections and differentiates the real coefficient along the
unit rotation field. With a smooth metric-compatible bundle connection and the round circle's
Levi-Civita connection, the angular lift of the rough Laplacian is the negative second
derivative of the angular lift of the section.

## Main results

* `CovariantDerivative.IsMetricCompatible.covariantDerivative_moebiusUnitSection_eq_zero`:
  a metric-compatible connection annihilates the unit section on its chart.
* `CovariantDerivative.IsMetricCompatible.moebiusAngularLift_covariantDerivative_rotationField`:
  the angular coefficient of the derivative along the rotation field is the angular derivative.
* `CovariantDerivative.IsMetricCompatible.moebiusAngularLift_roughLaplacian`:
  the rough Laplacian has angular coefficient `-f''`, where `f` is the angular lift.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Real Set
open scoped Bundle ContDiff InnerProductSpace Manifold Real RealInnerProductSpace
  TauCeti.RoundCircle Topology

namespace CovariantDerivative.IsMetricCompatible

open TauCeti

attribute [local instance] finrank_real_complex_fact'

local notation "Vₘ" => moebiusCore.Fiber
local notation "S" => Cₛ^∞⟮𝓡 1; ℝ, Vₘ⟯

local notation "rotField" =>
  (circleRotationField : Cₛ^∞⟮𝓡 1; EuclideanSpace ℝ (Fin 1), fun z : Circle ↦ TangentSpace (𝓡 1) z⟯)

/-- A metric-compatible connection annihilates the standard unit section at every point of
its chart, by `apply_eq_zero_of_finrank_eq_one_of_eventually_norm_eq_one`. -/
@[simp] theorem covariantDerivative_moebiusUnitSection_eq_zero
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible) (i : Bool)
    {z : Circle} (hz : z ∈ moebiusBaseSet i) : cov (moebiusUnitSection i) z = 0 := by
  have hz' := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hunit : ∀ᶠ y in 𝓝 z, ‖moebiusUnitSection i y‖ = 1 := by
    filter_upwards [(moebiusCore.localTriv i).open_baseSet.mem_nhds hz'] with y hy
    exact norm_moebiusUnitSection i (moebiusCore_localTriv_baseSet i ▸ hy)
  exact hcov.apply_eq_zero_of_finrank_eq_one_of_eventually_norm_eq_one (Module.finrank_self ℝ)
    ((contMDiffAt_moebiusUnitSection i hz 1).mdifferentiableAt one_ne_zero) hunit

private theorem moebiusCoordinate_covariantDerivative {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    (hcov : cov.IsMetricCompatible) {s : ∀ z, Vₘ z} (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun y ↦ TotalSpace.mk' ℝ y (s y)) z)
    (X : ∀ x : Circle, TangentSpace (𝓡 1) x) :
    moebiusCoordinate i (fun x ↦ cov s x (X x)) z =
      mvfderiv (𝓡 1) (moebiusCoordinate i (fun x ↦ s x)) z (X z) := by
  let e := moebiusCore.localTriv i
  let g := moebiusCoordinate i (fun x ↦ s x)
  let b := Module.Basis.singleton Unit ℝ
  have hz' : z ∈ e.baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hg : MDiffAt g z := by
    simpa only [g, e, funext (moebiusCoordinate_apply i s)] using
      (e.mdifferentiableAt_section_iff (𝓡 1) s hz').mp hs
  have hcoeff (k : Unit) :
      (fun y ↦ e.localFrameCoeff (𝓡 1) b k y (s y)) =ᶠ[𝓝 z] fun y ↦ b.coord k (g y) := by
    filter_upwards [e.open_baseSet.mem_nhds hz'] with y hy
    rw [e.localFrameCoeff_eq_coeff (b := b) (s := s) hy]
    rw [Module.Basis.coord_apply]
    change b.repr ((e ⟨y, s y⟩).2) k = b.repr (moebiusCoordinate i s y) k
    rw [moebiusCoordinate_apply]
  have hframe (k : Unit) : cov (e.localFrame b k) z = 0 := by
    have heq : moebiusUnitSection i =ᶠ[𝓝 z] e.localFrame b k := by
      filter_upwards [e.open_baseSet.mem_nhds hz'] with y hy
      rw [moebiusUnitSection_apply, e.localFrame_apply_of_mem_baseSet b hy,
        Manifold.basisAt_apply, e.symmL_apply hy, Module.Basis.singleton_apply]
    have hunit := (contMDiffAt_moebiusUnitSection i hz 1).mdifferentiableAt one_ne_zero
    rw [← cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem hunit heq,
      hcov.covariantDerivative_moebiusUnitSection_eq_zero i hz]
  have hcov' := cov.isCovariantDerivativeOnUniv.mono (subset_univ e.baseSet)
  rw [moebiusCoordinate_apply,
    TauCeti.Manifold.covariantDerivative_eq_frameCovariantDerivative_add_sum b hcov' hz' hs,
    TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp b hg.hasMFDerivAt hcoeff]
  simp only [hframe, smul_zero, Finset.sum_const_zero, add_zero]
  change (e ⟨z, e.symmL ℝ z (mvfderiv (𝓡 1) g z (X z))⟩).2 = mvfderiv (𝓡 1) g z (X z)
  rw [e.symmL_apply hz', e.apply_mk_symm hz']

/-- In the base-angle coordinate the metric covariant derivative along the rotation field is
the ordinary derivative of the angular coefficient. Use the local lift formula
`moebiusAngularLift_eq_coordinate` from the proof of `contDiff_moebiusAngularLift`. -/
theorem moebiusAngularLift_covariantDerivative_rotationField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible)
    {s : ∀ z, Vₘ z} (t : ℝ) (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun y ↦ TotalSpace.mk' ℝ y (s y)) (Circle.exp t)) :
    moebiusAngularLift (fun z ↦ cov s z (rotField z)) t = deriv (moebiusAngularLift s) t := by
  let z := Circle.exp t
  let i := moebiusCore.indexAt z
  let g := moebiusCoordinate i (fun x ↦ s x)
  have hi : z ∈ moebiusCore.baseSet i := moebiusCore.mem_baseSet_at z
  have hz : z ∈ moebiusBaseSet i := (moebiusCore_baseSet i) ▸ hi
  have hnear : ∀ᶠ u in 𝓝 t, Circle.exp u ∈ moebiusBaseSet i := by
    filter_upwards [Circle.exp.continuous.continuousAt.eventually_mem
      ((moebiusCore.isOpen_baseSet i).mem_nhds hi)] with u hu
    exact (moebiusCore_baseSet i) ▸ hu
  have hgc : MDiffAt g z := by
    simpa only [g, funext (moebiusCoordinate_apply i s)] using
      ((moebiusCore.localTriv i).mdifferentiableAt_section_iff
        (𝓡 1) s ((moebiusCore_localTriv_baseSet i).symm ▸ hz)).mp hs
  have hexp : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hchain : deriv (g ∘ Circle.exp) t = mvfderiv (𝓡 1) g z (rotField z) := by
    rw [Manifold.deriv_comp_curve hgc hexp, curveVelocity_circleExp]
  have hθ := (contMDiffAt_moebiusAngle i hz ∞).comp t contMDiff_circleExp.contMDiffAt
  have hdθ := hθ.contDiffAt.differentiableAt (by simp)
  have hsign : HasDerivAt (fun u ↦ moebiusLiftSign u (moebiusAngle i (Circle.exp u))) 0 t := by
    have hsin : sin ((t - moebiusAngle i (Circle.exp t)) / 2) = 0 := by
      apply Real.sin_eq_zero_iff_cos_eq.mpr
      simpa only [moebiusLiftSign_apply] using moebiusLiftSign_eq_one_or_eq_neg_one t
        (moebiusAngle i z) (by simp [z])
    have h := (((hasDerivAt_id t).sub hdθ.hasDerivAt).div_const 2).cos
    simpa only [moebiusLiftSign_apply, Pi.sub_apply, id_eq, Function.comp_apply, hsin,
      neg_zero, zero_mul] using h
  have hc := (hgc.comp t hexp).differentiableAt.hasDerivAt
  have hderiv := (hsign.mul hc).congr_of_eventuallyEq
    (hnear.mono fun u hu ↦ moebiusAngularLift_eq_coordinate s i hu)
  rw [hderiv.deriv, zero_mul, zero_add, hchain, moebiusAngularLift_eq_coordinate _ i hz]
  exact congrArg (moebiusLiftSign t (moebiusAngle i z) * ·)
    (moebiusCoordinate_covariantDerivative hcov i hz hs rotField)

/-- For a smooth metric-compatible connection with the round circle's Levi-Civita connection,
the rough Laplacian lifts to the negative second angular derivative. The rank-one rough-Laplacian
formula `roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul` uses
`eq_inner_circleRotationField_smul` and `divergence_circleRotationField`. -/
theorem moebiusAngularLift_roughLaplacian {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) =
      -deriv (deriv (moebiusAngularLift s)) := by
  let ds := cov.alongVectorField rotField s
  let dds := cov.alongVectorField rotField ds
  have hds : (ds : ∀ z, Vₘ z) = fun z ↦ cov s z (rotField z) :=
    funext (alongVectorField_apply cov rotField s)
  have hdds : (dds : ∀ z, Vₘ z) = fun z ↦ cov ds z (rotField z) :=
    funext (alongVectorField_apply cov rotField ds)
  have h : cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s = -(dds : ∀ z, Vₘ z) := by
    funext z
    let B : ∀ y : Circle, TangentSpace (𝓡 1) y := fun y ↦ rotField y
    have hdiv : Manifold.divergence (𝓡 1) B z = 0 := divergence_circleRotationField z
    have hrank := cov.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul
      s.contMDiff (B := B) (τ := ds) (x := z) (rotField).mdifferentiableAt
      ds.mdifferentiableAt (fun y v ↦ by
        have hv : v = ⟪B y, v⟫ • B y := eq_inner_circleRotationField_smul y v
        exact (congrArg (cov s y) hv).trans ((map_smul (cov s y) _ _).trans
          (congrArg (⟪B y, v⟫ • ·) (congrFun hds y).symm)))
    rw [hrank, hdiv, neg_zero, zero_smul, zero_sub, Pi.neg_apply, hdds]
  have h₁ : moebiusAngularLift ds = deriv (moebiusAngularLift s) := by
    rw [hds]
    funext t
    exact hcov.moebiusAngularLift_covariantDerivative_rotationField t s.mdifferentiableAt
  have h₂ : moebiusAngularLift dds = deriv (moebiusAngularLift ds) := by
    rw [hdds]
    funext t
    exact hcov.moebiusAngularLift_covariantDerivative_rotationField t ds.mdifferentiableAt
  rw [h, ← h₁, ← h₂]
  have hneg := congrArg (fun f : smoothTwoPiAntiperiodicFunctions ↦ (f : ℝ → ℝ))
    (map_neg moebiusSmoothSectionEquiv dds)
  funext t
  simpa only [ContMDiffSection.coe_neg, moebiusSmoothSectionEquiv_apply, Pi.neg_apply,
    Submodule.coe_neg] using congrFun hneg t

/-- The bundled directional derivative acts by angular differentiation. -/
theorem moebiusSmoothSectionEquiv_alongVectorField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    (moebiusSmoothSectionEquiv (cov.alongVectorField rotField s) : ℝ → ℝ) t =
      deriv (moebiusSmoothSectionEquiv s : ℝ → ℝ) t := by
  have hs : (moebiusSmoothSectionEquiv s : ℝ → ℝ) = moebiusAngularLift s :=
    funext (moebiusSmoothSectionEquiv_apply s)
  rw [moebiusSmoothSectionEquiv_apply, hs]
  rw [show (⇑(cov.alongVectorField rotField s)) = fun z ↦ cov s z (rotField z) from
    funext (alongVectorField_apply cov rotField s)]
  exact hcov.moebiusAngularLift_covariantDerivative_rotationField t s.mdifferentiableAt

/-- The bundled rough Laplacian acts by negative second angular differentiation. -/
theorem moebiusSmoothSectionEquiv_smoothRoughLaplacian
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    (moebiusSmoothSectionEquiv (cov.smoothRoughLaplacian
      (leviCivitaConnection (𝓡 1) Circle) s) : ℝ → ℝ) t =
        -deriv (deriv (moebiusSmoothSectionEquiv s : ℝ → ℝ)) t := by
  have hs : (moebiusSmoothSectionEquiv s : ℝ → ℝ) = moebiusAngularLift s :=
    funext (moebiusSmoothSectionEquiv_apply s)
  rw [moebiusSmoothSectionEquiv_apply, hs]
  rw [show (⇑(cov.smoothRoughLaplacian (leviCivitaConnection (𝓡 1) Circle) s)) =
      cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s from
        funext (smoothRoughLaplacian_apply cov (leviCivitaConnection (𝓡 1) Circle) s)]
  simpa only [Pi.neg_apply] using
    congrFun (hcov.moebiusAngularLift_roughLaplacian s) t

/-- The angular lift of the bundled derivative along the rotation field is the angular
derivative of the section lift. -/
@[simp] theorem moebiusAngularLift_alongVectorField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    moebiusAngularLift (cov.alongVectorField rotField s) t = deriv (moebiusAngularLift s) t := by
  have hs : (moebiusSmoothSectionEquiv s : ℝ → ℝ) = moebiusAngularLift s :=
    funext (moebiusSmoothSectionEquiv_apply s)
  simpa only [moebiusSmoothSectionEquiv_apply, hs] using
    hcov.moebiusSmoothSectionEquiv_alongVectorField s t

/-- The angular lift of the bundled rough Laplacian is the negative second angular derivative
of the section lift. -/
@[simp] theorem moebiusAngularLift_smoothRoughLaplacian
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    moebiusAngularLift (cov.smoothRoughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) t =
      -deriv (deriv (moebiusAngularLift s)) t := by
  have hs : (moebiusSmoothSectionEquiv s : ℝ → ℝ) = moebiusAngularLift s :=
    funext (moebiusSmoothSectionEquiv_apply s)
  simpa only [moebiusSmoothSectionEquiv_apply, hs] using
    hcov.moebiusSmoothSectionEquiv_smoothRoughLaplacian s t

end CovariantDerivative.IsMetricCompatible
