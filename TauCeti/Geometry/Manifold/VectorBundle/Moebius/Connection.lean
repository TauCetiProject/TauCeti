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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Circle

/-!
# Metric-compatible connections on the Möbius line

The results of this file hold for every metric-compatible connection on the Möbius line. Such a
connection annihilates the unit sections of the two standard trivializations, and in each of these
charts it differentiates the real coordinate of a section. Along the unit rotation field it
differentiates the angular lift of a section. If the connection is smooth, then, with the round
circle's Levi-Civita connection, the angular lift of the rough Laplacian of a smooth section is the
negative second derivative of the angular lift of the section.

## Main results

In the namespace `CovariantDerivative.IsMetricCompatible`:

* `covariantDerivative_moebiusUnitSection_eq_zero`: a metric-compatible connection annihilates the
  unit section on its chart.
* `moebiusCoordinate_covariantDerivative`: the chart coordinate of the covariant derivative along
  any vector field is the derivative of the chart coordinate.
* `moebiusAngularLift_covariantDerivative_circleRotationField`: the angular coefficient of the
  derivative along the rotation field is the angular derivative.
* `moebiusAngularLift_roughLaplacian`: the rough Laplacian has angular coefficient `-f''`, where
  `f` is the angular lift.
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
its chart. -/
@[simp] theorem covariantDerivative_moebiusUnitSection_eq_zero
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible) (i : Bool)
    {z : Circle} (hz : z ∈ moebiusBaseSet i) : cov (moebiusUnitSection i) z = 0 := by
  have hz' := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hunit : ∀ᶠ y in 𝓝 z, ‖moebiusUnitSection i y‖ = 1 := by
    filter_upwards [(moebiusCore.localTriv i).open_baseSet.mem_nhds hz'] with y hy
    exact norm_moebiusUnitSection i (moebiusCore_localTriv_baseSet i ▸ hy)
  exact hcov.apply_eq_zero_of_finrank_eq_one_of_eventually_norm_eq_one (Module.finrank_self ℝ)
    ((contMDiffAt_moebiusUnitSection i hz 1).mdifferentiableAt one_ne_zero) hunit

/-- In a standard chart, a metric-compatible connection on the Möbius line is the derivative of the
coordinate: the chart-`i` coordinate of `cov s · X` at `z` is the derivative at `z` of the
chart-`i` coordinate of `s`, applied to `X z`. -/
theorem moebiusCoordinate_covariantDerivative {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    (hcov : cov.IsMetricCompatible) {s : ∀ z, Vₘ z} (i : Bool) {z : Circle}
    (hz : z ∈ moebiusBaseSet i) (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun y ↦ TotalSpace.mk' ℝ y (s y)) z) (X : ∀ x : Circle, TangentSpace (𝓡 1) x) :
    moebiusCoordinate i (fun x ↦ cov s x (X x)) z =
      mvfderiv (𝓡 1) (moebiusCoordinate i s) z (X z) := by
  have hz' : z ∈ (moebiusCore.localTriv i).baseSet := (moebiusCore_localTriv_baseSet i).symm ▸ hz
  have hframe (k : Unit) :
      cov ((moebiusCore.localTriv i).localFrame (Module.Basis.singleton Unit ℝ) k) z = 0 := by
    rw [localFrame_moebiusCore_localTriv_singleton,
      hcov.covariantDerivative_moebiusUnitSection_eq_zero i hz]
  rw [moebiusCoordinate_apply, funext (moebiusCoordinate_apply i s)]
  exact TauCeti.Manifold.snd_covariantDerivative_eq_mvfderiv_of_parallel
    (Module.Basis.singleton Unit ℝ) (cov.isCovariantDerivativeOnUniv.mono (subset_univ _)) hz' hs
    hframe (X z)

/-- For a metric-compatible connection `cov` and a section `s` differentiable at `Circle.exp t`,
the angular lift of the covariant derivative of `s` along the rotation field is, at `t`, the
derivative of the angular lift of `s`. -/
theorem moebiusAngularLift_covariantDerivative_circleRotationField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} (hcov : cov.IsMetricCompatible)
    {s : ∀ z, Vₘ z} (t : ℝ) (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ))
      (fun y ↦ TotalSpace.mk' ℝ y (s y)) (Circle.exp t)) :
    moebiusAngularLift (fun z ↦ cov s z (rotField z)) t = deriv (moebiusAngularLift s) t := by
  let z := Circle.exp t
  let i := moebiusCore.indexAt z
  have hz : z ∈ moebiusBaseSet i := mem_moebiusBaseSet_indexAt z
  have hg := (mdifferentiableAt_section_iff_mdifferentiableAt_moebiusCoordinate i hz s).1 hs
  have hexp : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hc : HasDerivAt (moebiusCoordinate i s ∘ Circle.exp)
      (mvfderiv (𝓡 1) (moebiusCoordinate i s) z (rotField z)) t := by
    rw [← curveVelocity_circleExp, ← Manifold.deriv_comp_curve hg hexp]
    exact (hg.comp t hexp).differentiableAt.hasDerivAt
  have hderiv := ((hasDerivAt_moebiusLiftSign_moebiusAngle i hz).mul hc).congr_of_eventuallyEq
    (moebiusAngularLift_eventuallyEq_coordinate s i hz)
  rw [hderiv.deriv, zero_mul, zero_add, moebiusAngularLift_eq_coordinate _ i hz,
    hcov.moebiusCoordinate_covariantDerivative i hz hs rotField]

/-- The angular lift of the bundled derivative along the rotation field is the angular
derivative of the section lift. -/
@[simp] theorem moebiusAngularLift_alongVectorField_circleRotationField
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    moebiusAngularLift (cov.alongVectorField rotField s) t = deriv (moebiusAngularLift s) t := by
  rw [funext (alongVectorField_apply cov rotField s)]
  exact hcov.moebiusAngularLift_covariantDerivative_circleRotationField t s.mdifferentiableAt

/-- For a smooth metric-compatible connection with the round circle's Levi-Civita connection,
the rough Laplacian lifts to the negative second angular derivative. -/
theorem moebiusAngularLift_roughLaplacian {cov : CovariantDerivative (𝓡 1) ℝ Vₘ}
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) (s : S) :
    moebiusAngularLift (cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) =
      -deriv (deriv (moebiusAngularLift s)) := by
  let ds := cov.alongVectorField rotField s
  have h : cov.roughLaplacian (leviCivitaConnection (𝓡 1) Circle) s =
      -(cov.alongVectorField rotField ds : ∀ z, Vₘ z) := by
    funext z
    -- `Circle` is the unit sphere of `ℂ` only after unfolding, so unification, and not instance
    -- search, has to find the structures on the bundle.
    apply +allowSynthFailures roughLaplacian_eq_neg_alongVectorField_circleRotationField
  have h₁ : moebiusAngularLift ds = deriv (moebiusAngularLift s) :=
    funext (hcov.moebiusAngularLift_alongVectorField_circleRotationField s)
  funext t
  rw [h, moebiusAngularLift_neg, hcov.moebiusAngularLift_alongVectorField_circleRotationField ds,
    h₁, Pi.neg_apply]

/-- The angular lift of the bundled rough Laplacian is the negative second angular derivative
of the section lift. -/
@[simp] theorem moebiusAngularLift_smoothRoughLaplacian
    {cov : CovariantDerivative (𝓡 1) ℝ Vₘ} [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (s : S) (t : ℝ) :
    moebiusAngularLift (cov.smoothRoughLaplacian (leviCivitaConnection (𝓡 1) Circle) s) t =
      -deriv (deriv (moebiusAngularLift s)) t := by
  rw [funext (smoothRoughLaplacian_apply cov (leviCivitaConnection (𝓡 1) Circle) s),
    hcov.moebiusAngularLift_roughLaplacian s, Pi.neg_apply]

end CovariantDerivative.IsMetricCompatible
