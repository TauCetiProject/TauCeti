/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Difference
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Varying the connection along a fixed curve

For a smooth family of ambient metrics, this file gives the parameter derivative of the
Levi-Civita derivative of a fixed field along a fixed curve, both within a set and on the
whole parameter line. The along-curve difference law identifies it with the variation of the
ambient connection evaluated on the field and velocity. Taking the velocity field gives the
corresponding acceleration derivatives.

The Koszul formula computes twice the metric pairing of the derivative with a test vector,
and the derivative vanishes wherever the first variation of the metric is parallel.
The metric parameter path is differentiable at the evaluation time. Near that time, each
connection is Levi-Civita for the corresponding metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.2, and the correction.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily I M IP P) {c : ℝ → P} {t u : ℝ}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {γ : ℝ → M} (V : ∀ r, TangentSpace I (γ r))

/-- At a curve parameter `u` where `S` has unique derivatives, the metric-parameter derivative
of `alongCurveWithin γ V S u` evaluates the connection variation on `V u` and the within
velocity `curveVelocityWithin I γ S u`. The connection variation is the derivative at `t`
of the difference tensors `D s - D t` at `γ u`. -/
theorem hasDerivAt_alongCurveWithin_of_isLeviCivitaConnection {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u) :
    HasDerivAt (F := E) (fun s ↦ (D s).alongCurveWithin γ V S u)
      (deriv (fun s ↦ (D s).difference (D t) (γ u)) t (V u)
        (curveVelocityWithin I γ S u)) t := by
  have h := (TauCeti.hasDerivAt_clm_apply₂ (F := E) (F' := E) (G := E)).mp
    (g.hasDerivAt_difference_of_isLeviCivitaConnection hc hD (γ u))
      (V u) (curveVelocityWithin I γ S u)
  refine HasDerivAt.congr_of_eventuallyEq (F := E)
    (HasDerivAt.add_const (F := E) ((D t).alongCurveWithin γ V S u) h) ?_
  exact Filter.Eventually.of_forall fun s ↦
    (sub_eq_iff_eq_add.1 ((D s).alongCurveWithin_sub_alongCurveWithin (D t) V hS hγ))

/-- The parameter derivative of the Levi-Civita derivative along a fixed curve evaluates
the connection variation on the field and velocity. The variation differentiates the
difference tensors `D s - D t` at the fixed point `γ u`. -/
theorem hasDerivAt_alongCurve_of_isLeviCivitaConnection
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u) :
    HasDerivAt (F := E) (fun s ↦ (D s).alongCurve γ V u)
      (deriv (fun s ↦ (D s).difference (D t) (γ u)) t (V u) (curveVelocity I γ u)) t := by
  simpa only [alongCurveWithin_univ, curveVelocityWithin_univ] using
    g.hasDerivAt_alongCurveWithin_of_isLeviCivitaConnection V hc hD uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt

/-- The metric-parameter derivative of the acceleration of a fixed curve within `S`
evaluates the connection variation on the pair of within velocities. The variation
is the derivative at `t` of the difference tensors `D s - D t` at `γ u`. -/
theorem hasDerivAt_accelerationWithin_of_isLeviCivitaConnection {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u) :
    HasDerivAt (F := E) (fun s ↦ (D s).accelerationWithin γ S u)
      (deriv (fun s ↦ (D s).difference (D t) (γ u)) t
        (curveVelocityWithin I γ S u) (curveVelocityWithin I γ S u)) t := by
  simpa only [accelerationWithin_def] using
    g.hasDerivAt_alongCurveWithin_of_isLeviCivitaConnection (curveVelocityWithin I γ S) hc hD hS hγ

/-- The parameter derivative of acceleration along a fixed curve evaluates the connection
variation on the velocity pair. The variation is the derivative at `t` of the
difference tensors `D s - D t` at `γ u`. -/
theorem hasDerivAt_acceleration_of_isLeviCivitaConnection
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u) :
    HasDerivAt (F := E) (fun s ↦ (D s).acceleration γ u)
      (deriv (fun s ↦ (D s).difference (D t) (γ u)) t
        (curveVelocity I γ u) (curveVelocity I γ u)) t := by
  simpa only [accelerationWithin_univ, curveVelocityWithin_univ] using
    g.hasDerivAt_accelerationWithin_of_isLeviCivitaConnection hc hD uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt

/-- Twice the metric pairing of the variation of the covariant derivative within `S` with
`w` is the Koszul expression `(∇_v h)(V u, w) + (∇_{V u} h)(v, w) - (∇_w h)(v, V u)`,
where `v` is the within velocity and `h` is the first variation of the metric. -/
theorem two_mul_apply_deriv_alongCurveWithin_eq_derivBilinearTensor {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u)
    (w : TangentSpace I (γ u)) :
    2 * g (c t, γ u) (deriv (F := E) (fun s ↦ (D s).alongCurveWithin γ V S u) t) w =
      (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (V u) w (curveVelocityWithin I γ S u) +
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocityWithin I γ S u) w (V u) -
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocityWithin I γ S u) (V u) w := by
  rw [HasDerivAt.deriv (F := E)
    (g.hasDerivAt_alongCurveWithin_of_isLeviCivitaConnection V hc hD hS hγ)]
  exact g.two_mul_apply_deriv_difference_eq_derivBilinearTensor hc hD (γ u)
    (V u) (curveVelocityWithin I γ S u) w

/-- Twice the metric pairing of the covariant derivative variation along a fixed curve with
`w` is the Koszul expression for the field and the curve velocity. -/
theorem two_mul_apply_deriv_alongCurve_eq_derivBilinearTensor
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u)
    (w : TangentSpace I (γ u)) :
    2 * g (c t, γ u) (deriv (F := E) (fun s ↦ (D s).alongCurve γ V u) t) w =
      (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (V u) w (curveVelocity I γ u) +
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocity I γ u) w (V u) -
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocity I γ u) (V u) w := by
  simpa only [alongCurveWithin_univ, curveVelocityWithin_univ] using
    g.two_mul_apply_deriv_alongCurveWithin_eq_derivBilinearTensor V
      hc hD uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt w

/-- Twice the metric pairing of the acceleration variation within `S` with `w` is
`2 (∇_v h)(v, w) - (∇_w h)(v, v)`, where `v` is the within velocity. -/
theorem two_mul_apply_deriv_accelerationWithin_eq_derivBilinearTensor {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u)
    (w : TangentSpace I (γ u)) :
    2 * g (c t, γ u) (deriv (F := E) (fun s ↦ (D s).accelerationWithin γ S u) t) w =
      2 * (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocityWithin I γ S u) w (curveVelocityWithin I γ S u) -
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocityWithin I γ S u) (curveVelocityWithin I γ S u) w := by
  simpa only [accelerationWithin_def, two_mul] using
    g.two_mul_apply_deriv_alongCurveWithin_eq_derivBilinearTensor (curveVelocityWithin I γ S)
      hc hD hS hγ w

/-- Twice the metric pairing of the acceleration variation with `w` equals
`2 (∇_v h)(v, w) - (∇_w h)(v, v)`, with `v` the curve velocity and `h` the first
variation of the metric. -/
theorem two_mul_apply_deriv_acceleration_eq_derivBilinearTensor
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u)
    (w : TangentSpace I (γ u)) :
    2 * g (c t, γ u) (deriv (F := E) (fun s ↦ (D s).acceleration γ u) t) w =
      2 * (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocity I γ u) w (curveVelocity I γ u) -
        (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1))
          (γ u) (curveVelocity I γ u) (curveVelocity I γ u) w := by
  simpa only [accelerationWithin_univ, curveVelocityWithin_univ] using
    g.two_mul_apply_deriv_accelerationWithin_eq_derivBilinearTensor
      hc hD uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt w

/-- If the first variation of the metric is parallel at the evaluation point, the
metric-parameter derivative of the covariant derivative of any fixed field within `S` is zero. -/
theorem hasDerivAt_alongCurveWithin_zero_of_derivBilinearTensor_eq_zero {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u)
    (hh : (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) (γ u) = 0) :
    HasDerivAt (F := E) (fun s ↦ (D s).alongCurveWithin γ V S u) 0 t := by
  have hzero := g.deriv_difference_eq_zero_of_derivBilinearTensor_eq_zero hc hD hh
  apply HasDerivAt.congr_deriv (F := E)
    (g.hasDerivAt_alongCurveWithin_of_isLeviCivitaConnection V hc hD hS hγ)
  rw [hzero]
  simp only [zero_apply]
  -- The tangent space is a type synonym for the model space with the same zero.
  rfl

/-- A parallel first metric variation gives zero parameter derivative of the covariant
derivative of any fixed field along a curve. -/
theorem hasDerivAt_alongCurve_zero_of_derivBilinearTensor_eq_zero
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u)
    (hh : (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) (γ u) = 0) :
    HasDerivAt (F := E) (fun s ↦ (D s).alongCurve γ V u) 0 t := by
  simpa only [alongCurveWithin_univ] using
    g.hasDerivAt_alongCurveWithin_zero_of_derivBilinearTensor_eq_zero V
      hc hD uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt hh

/-- A parallel first metric variation gives zero parameter derivative of the acceleration
within `S` at the evaluation point. -/
theorem hasDerivAt_accelerationWithin_zero_of_derivBilinearTensor_eq_zero {S : Set ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hS : UniqueDiffWithinAt ℝ S u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ S u)
    (hh : (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) (γ u) = 0) :
    HasDerivAt (F := E) (fun s ↦ (D s).accelerationWithin γ S u) 0 t := by
  simpa only [accelerationWithin_def] using
    g.hasDerivAt_alongCurveWithin_zero_of_derivBilinearTensor_eq_zero (curveVelocityWithin I γ S)
      hc hD hS hγ hh

/-- A first variation of the metric that is parallel at a point contributes zero
parameter derivative to the acceleration of a fixed curve through that point. -/
theorem hasDerivAt_acceleration_zero_of_derivBilinearTensor_eq_zero
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hD : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (D s))
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ u)
    (hh : (D t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) (γ u) = 0) :
    HasDerivAt (F := E) (fun s ↦ (D s).acceleration γ u) 0 t := by
  simpa only [accelerationWithin_univ] using
    g.hasDerivAt_accelerationWithin_zero_of_derivBilinearTensor_eq_zero
      hc hD uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt hh

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
