/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Incompressible.CauchyFormula

/-!
# Checks: rigid rotation of the plane

On an oriented plane with rotation `J` by `π/2`, the rigid rotation `u x = J x` with pressure
`p x = ‖x‖² / 2` is a stationary solution of the Euler equations: `(u·∇)u = J (J x) = −x = −∇p`
(`Orientation.add_fderiv_rightAngleRotation_add_gradient_eq_zero`), and `u` is divergence-free
(`Orientation.trace_rightAngleRotation`). Its scalar vorticity is `2`
(`Orientation.scalarVorticity_rightAngleRotation`), the sign fixed by the convention
`ω = ∂₁u₂ − ∂₂u₁` for the counterclockwise rotation `(−x₂, x₁)`. The flow satisfies the hypotheses
of the pressure Poisson equation `−Δp = trace ((∇u)²)`, and the two sides, computed independently,
are both `−2`: the Laplacian of `‖x‖² / 2` is the dimension of the plane, and `J² = −1`.

The flow map at time `t` is the rotation by the angle `t`
(`Orientation.isFlowOn_rightAngleRotation`). The flow satisfies the hypotheses of the conservation
of the scalar vorticity along trajectories.
-/

public section

open Module Set
open scoped Gradient InnerProductSpace Laplacian

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

local notation "J" => o.rightAngleRotation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private theorem gradient_norm_sq_div_two (x : E) : ∇ (fun y : E ↦ (‖y‖ ^ 2 / 2 : ℝ)) x = x := by
  simpa [div_eq_inv_mul] using TauCeti.gradient_mul_norm_sq_add (E := E) 1 0 x

/-- **Rigid rotation solves the Euler equations.** The stationary velocity `u x = J x` with
pressure `p x = ‖x‖² / 2` satisfies `∂ₜu + (u·∇)u + ∇p = 0` everywhere. -/
theorem add_fderiv_rightAngleRotation_add_gradient_eq_zero (t : ℝ) (x : E) :
    deriv (fun _ : ℝ ↦ J x) t + fderiv ℝ J x (J x) + ∇ (fun y : E ↦ (‖y‖ ^ 2 / 2 : ℝ)) x = 0 := by
  simp [LinearIsometryEquiv.fderiv, gradient_norm_sq_div_two]

/-- The pressure Poisson equation `−Δp = trace ((∇u)²)` applies to the rigid rotation. -/
example (x : E) :
    -Δ (fun y : E ↦ (‖y‖ ^ 2 / 2 : ℝ)) x =
      LinearMap.trace ℝ E (fderiv ℝ J x * fderiv ℝ J x : E →L[ℝ] E) :=
  TauCeti.neg_laplacian_eq_trace_fderiv_mul_fderiv (u := fun _ ↦ J)
    (p := fun _ y ↦ (‖y‖ ^ 2 / 2 : ℝ)) (t := 0)
    ((J : E →L[ℝ] E).contDiff.comp contDiff_snd).contDiffAt
    ((contDiff_norm_sq ℝ).div_const 2).contDiffAt
    (.of_forall fun y ↦ o.add_fderiv_rightAngleRotation_add_gradient_eq_zero 0 y)
    (.of_forall fun _ ↦ by rw [LinearIsometryEquiv.fderiv]; exact o.trace_rightAngleRotation)

/-- The left-hand side of the Poisson equation for the rigid rotation is `−Δ (‖x‖² / 2) = −2`. -/
example (x : E) : -Δ (fun y : E ↦ (‖y‖ ^ 2 / 2 : ℝ)) x = -2 := by
  have hp : (fun y : E ↦ (‖y‖ ^ 2 / 2 : ℝ)) = (2⁻¹ : ℝ) • fun y : E ↦ ‖y‖ ^ 2 := by
    ext y
    simp [div_eq_inv_mul]
  rw [hp, InnerProductSpace.laplacian_smul _ (contDiff_norm_sq ℝ).contDiffAt,
    TauCeti.laplacian_norm_sq, (Fact.out : finrank ℝ E = 2)]
  norm_num

/-- The right-hand side of the Poisson equation for the rigid rotation is `trace (J²) = −2`. -/
example (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ J x * fderiv ℝ J x : E →L[ℝ] E) = -2 := by
  have hJJ : (J : E →L[ℝ] E) * (J : E →L[ℝ] E) = -1 := by
    ext y
    simp
  rw [LinearIsometryEquiv.fderiv, hJJ, ContinuousLinearMap.one_def,
    ContinuousLinearMap.toLinearMap_neg, map_neg, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    (Fact.out : finrank ℝ E = 2), Nat.cast_ofNat]

/-- **The flow of the rigid rotation.** The flow map at time `t` of the velocity `u x = J x` is the
rotation by the angle `t`. -/
theorem isFlowOn_rightAngleRotation (b : ℝ) :
    TauCeti.IsFlowOn (fun _ : ℝ ↦ J) (fun t x ↦ o.rotation (t : Real.Angle) x) 0 b where
  initial x := by simp
  isIntegralCurveOn x t _ := by
    simp only [rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    refine (((Real.hasDerivAt_cos t).smul_const x).add
      ((Real.hasDerivAt_sin t).smul_const (J x))).hasDerivWithinAt.congr_deriv ?_
    simp [add_comm]

/-- The scalar vorticity of the rigid rotation is constant along the trajectories, by Cauchy's
formula. -/
example {t b : ℝ} (ht : t ∈ Icc 0 b) (x : E) :
    o.scalarVorticity J (o.rotation (t : Real.Angle) x) = o.scalarVorticity J x :=
  o.scalarVorticity_flow_eq (u := fun _ ↦ J) (p := fun _ y ↦ (‖y‖ ^ 2 / 2 : ℝ)) (K := 1)
    (o.isFlowOn_rightAngleRotation b) (fun _ _ ↦ (J).lipschitzWith) (fun _ _ ↦ (J).differentiable)
    (by simpa only [LinearIsometryEquiv.fderiv] using continuousOn_const)
    (fun _ _ ↦ ((contDiff_norm_sq ℝ).div_const 2).differentiable one_ne_zero)
    (by simpa only [gradient_norm_sq_div_two] using continuousOn_snd)
    (fun s _ y ↦ by
      have h := o.add_fderiv_rightAngleRotation_add_gradient_eq_zero s y
      rw [deriv_const, zero_add] at h
      rw [h, neg_zero]
      exact hasDerivWithinAt_const _ _ _)
    (fun _ _ _ ↦ by rw [LinearIsometryEquiv.fderiv]; exact o.trace_rightAngleRotation) ht x

end Orientation
