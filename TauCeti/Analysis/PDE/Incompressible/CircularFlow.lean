/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Circular flows in an oriented Euclidean plane

Let `J` be the quarter turn `o.rightAngleRotation` of an oriented Euclidean plane `E`. For a real
function `ρ`, the **circular flow** with angular velocity profile `ρ` is the velocity field

`u(x) = ρ(‖x‖²) J x`,

which rotates the circle of radius `r` about the origin rigidly at angular velocity `ρ(r²)`. Its
flow lines are these circles. Rigid rotation (`ρ = 1`) and the Lamb–Oseen vortex are circular
flows, and so is the point vortex (`ρ(s) = Γ / (2π s)`) away from the origin.

The differential calculus of such a field is governed by the function `B(s) = s ρ(s)`, which is
`1 / (2π)` times the circulation of `u` around the circle `‖x‖² = s`. This file proves:

* `Orientation.trace_fderiv_circularFlow`, `Orientation.isSolenoidalOn_circularFlow`: `u` is
  divergence free.
* `Orientation.fderiv_circularFlow_sub_adjoint`, `Orientation.scalarVorticity_circularFlow`: its
  vorticity tensor is `∇u - (∇u)† = 2 B'(‖x‖²) J`, so its scalar vorticity is `ω(x) = 2 B'(‖x‖²)`.
* `Orientation.fderiv_circularFlow_apply_self`: its convective term is the centripetal
  acceleration `(u · ∇) u = -ρ(‖x‖²)² x`.
* `Orientation.fderiv_circularFlow_apply_self_add_gradient_circularPressure`: this acceleration is
  balanced by the radial pressure `p(x) = ½ ∫₀^{‖x‖²} ρ²` of `TauCeti.circularPressure`:
  `(u · ∇) u + ∇p = 0`. So every circular flow with a continuous profile `ρ` that is
  differentiable at `‖x‖²` satisfies the stationary Euler equations at `x`.
* `Orientation.laplacian_circularFlow`: its vector Laplacian is `Δu(x) = 4 B''(‖x‖²) J x`.
* `Orientation.isFlowOn_circularFlow`: its flow turns each point `x` about the origin at the
  constant angular velocity `ρ(‖x‖²)`.

All identities are pointwise. The identities for the velocity field use the regularity of `ρ`
only at `‖x‖²`; the pressure identities instead assume `ρ` continuous everywhere, since
`p(x)` integrates `ρ²` over `[0, ‖x‖²]`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press, 2002, §2.2.1 (radial vorticity and circular flows).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial pressure `p(x) = ½ ∫₀^{‖x‖²} ρ(r)² dr` balancing the centripetal acceleration of the
circular flow with angular velocity profile `ρ`. -/
def circularPressure (ρ : ℝ → ℝ) (x : E) : ℝ :=
  (∫ r in (0 : ℝ)..‖x‖ ^ 2, ρ r ^ 2) / 2

theorem circularPressure_apply (ρ : ℝ → ℝ) (x : E) :
    circularPressure ρ x = (∫ r in (0 : ℝ)..‖x‖ ^ 2, ρ r ^ 2) / 2 :=
  (rfl)

/-- The gradient of the circular pressure is `∇p(x) = ρ(‖x‖²)² x`. -/
theorem hasGradientAt_circularPressure [InnerProductSpace ℝ E] [CompleteSpace E] {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (x : E) : HasGradientAt (circularPressure ρ) (ρ (‖x‖ ^ 2) ^ 2 • x) x := by
  have hF : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, ρ r ^ 2) (ρ (‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) :=
    intervalIntegral.integral_hasDerivAt_right ((hρ.pow 2).intervalIntegrable _ _)
      (hρ.pow 2).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hρ.pow 2).continuousAt
  have h := (hF.comp_hasFDerivAt x ((hasFDerivAt_id x).norm_sq)).mul_const (2⁻¹ : ℝ)
  simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] at h
  have hfun : circularPressure ρ = fun y : E ↦ (∫ r in (0 : ℝ)..‖y‖ ^ 2, ρ r ^ 2) * 2⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  refine h.congr_fderiv ?_
  ext h'
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    toDual_apply_apply, real_inner_smul_left]
  ring

end TauCeti

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))

local notation "J" => o.rightAngleRotation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- The **circular flow** with angular velocity profile `ρ`: the velocity field
`x ↦ ρ(‖x‖²) J x`, which turns the circle of radius `r` about the origin rigidly at angular
velocity `ρ(r²)`, counterclockwise for the orientation `o` where `ρ > 0`. -/
def circularFlow (ρ : ℝ → ℝ) (x : E) : E :=
  ρ (‖x‖ ^ 2) • J x

theorem circularFlow_apply (ρ : ℝ → ℝ) (x : E) : o.circularFlow ρ x = ρ (‖x‖ ^ 2) • J x :=
  (rfl)

@[simp]
theorem circularFlow_zero (ρ : ℝ → ℝ) : o.circularFlow ρ (0 : E) = 0 := by
  simp [circularFlow_apply]

@[simp]
theorem inner_circularFlow_self (ρ : ℝ → ℝ) (x : E) : ⟪o.circularFlow ρ x, x⟫ = 0 := by
  simp [circularFlow_apply, real_inner_smul_left]

@[simp]
theorem norm_circularFlow (ρ : ℝ → ℝ) (x : E) : ‖o.circularFlow ρ x‖ = |ρ (‖x‖ ^ 2)| * ‖x‖ := by
  simp [circularFlow_apply, norm_smul]

variable {o} in
theorem contDiff_circularFlow {n : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ n ρ) :
    ContDiff ℝ n (o.circularFlow ρ) :=
  (hρ.comp (contDiff_norm_sq ℝ)).smul
    (o.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)

variable {o} in
theorem contDiffAt_circularFlow {n : WithTop ℕ∞} {ρ : ℝ → ℝ} {x : E}
    (hρ : ContDiffAt ℝ n ρ (‖x‖ ^ 2)) : ContDiffAt ℝ n (o.circularFlow ρ) x :=
  (hρ.comp x (contDiff_norm_sq ℝ).contDiffAt).smul
    (o.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt)

/-- The derivative of a circular flow: `Du(x) h = ρ(‖x‖²) J h + 2 ρ'(‖x‖²) ⟪x, h⟫ J x`. -/
theorem hasFDerivAt_circularFlow {ρ : ℝ → ℝ} {ρ' : ℝ} {x : E}
    (hρ : HasDerivAt ρ ρ' (‖x‖ ^ 2)) :
    HasFDerivAt (o.circularFlow ρ)
      (ρ (‖x‖ ^ 2) • (o.rightAngleRotation.toContinuousLinearEquiv : E →L[ℝ] E) +
        (innerSL ℝ ((2 * ρ') • x)).smulRight (J x)) x := by
  have hc := hρ.comp_hasFDerivAt x ((hasFDerivAt_id x).norm_sq)
  refine (hc.smul
    (o.rightAngleRotation.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)).congr_fderiv
    ?_
  ext h
  simp [mul_comm, mul_left_comm]

/-- The derivative of a circular flow in the direction `h`. -/
theorem fderiv_circularFlow_apply {ρ : ℝ → ℝ} {x : E} (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2))
    (h : E) :
    fderiv ℝ (o.circularFlow ρ) x h =
      ρ (‖x‖ ^ 2) • J h + (2 * deriv ρ (‖x‖ ^ 2) * ⟪x, h⟫) • J x := by
  rw [(o.hasFDerivAt_circularFlow hρ.hasDerivAt).fderiv]
  simp

/-- A circular flow is divergence free: `tr (Du(x)) = 0`. -/
theorem trace_fderiv_circularFlow {ρ : ℝ → ℝ} {x : E} (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    LinearMap.trace ℝ E (fderiv ℝ (o.circularFlow ρ) x) = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hterm (i : Fin (Module.finrank ℝ E)) :
      ⟪b i, (fderiv ℝ (o.circularFlow ρ) x : E →ₗ[ℝ] E) (b i)⟫ =
        2 * deriv ρ (‖x‖ ^ 2) * (⟪x, b i⟫ * ⟪b i, J x⟫) := by
    rw [ContinuousLinearMap.coe_coe, o.fderiv_circularFlow_apply hρ, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_rightAngleRotation_right,
      areaForm_apply_self]
    ring
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp_rw [hterm, ← Finset.mul_sum, b.sum_inner_mul_inner, inner_rightAngleRotation_right,
    areaForm_apply_self, neg_zero, mul_zero]

/-- A circular flow with a `C¹` profile is solenoidal on the whole plane, for every additive Haar
measure. -/
theorem isSolenoidalOn_circularFlow [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) :
    IsSolenoidalOn μ ⊤ (o.circularFlow ρ) :=
  (contDiff_circularFlow hρ).contDiffOn.isSolenoidalOn_iff.mpr fun _ _ ↦
    o.trace_fderiv_circularFlow (hρ.differentiable one_ne_zero _)

/-- The convective term of a circular flow is its centripetal acceleration:
`(u · ∇) u (x) = Du(x) (u(x)) = -ρ(‖x‖²)² x`. -/
theorem fderiv_circularFlow_apply_self {ρ : ℝ → ℝ} {x : E}
    (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    fderiv ℝ (o.circularFlow ρ) x (o.circularFlow ρ x) = -(ρ (‖x‖ ^ 2) ^ 2 • x) := by
  rw [o.fderiv_circularFlow_apply hρ, circularFlow_apply, real_inner_smul_right,
    inner_rightAngleRotation_right, areaForm_apply_self, map_smul,
    rightAngleRotation_rightAngleRotation, smul_smul]
  simp [sq]

/-- **Circular flows are stationary Euler flows.** The centripetal acceleration of a circular flow
is balanced by the gradient of the circular pressure: `(u · ∇) u + ∇p = 0`. -/
theorem fderiv_circularFlow_apply_self_add_gradient_circularPressure {ρ : ℝ → ℝ} {x : E}
    (hρ : Continuous ρ) (hρx : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    fderiv ℝ (o.circularFlow ρ) x (o.circularFlow ρ x) + ∇ (circularPressure ρ) x = 0 := by
  rw [o.fderiv_circularFlow_apply_self hρx, (hasGradientAt_circularPressure hρ x).gradient,
    neg_add_cancel]

/-- **The vorticity of a circular flow.** The antisymmetric part of the derivative of a circular
flow is `Du(x) - Du(x)† = 2 B'(‖x‖²) J` with `B(s) = s ρ(s)`: the scalar vorticity is
`ω(x) = 2 B'(‖x‖²) = 2 ρ(‖x‖²) + 2 ‖x‖² ρ'(‖x‖²)`. -/
theorem fderiv_circularFlow_sub_adjoint {ρ : ℝ → ℝ} {x : E}
    (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    fderiv ℝ (o.circularFlow ρ) x - ContinuousLinearMap.adjoint (fderiv ℝ (o.circularFlow ρ) x) =
      (2 * deriv (fun s ↦ s * ρ s) (‖x‖ ^ 2)) •
        (o.rightAngleRotation.toContinuousLinearEquiv : E →L[ℝ] E) := by
  have hB : deriv (fun s ↦ s * ρ s) (‖x‖ ^ 2) = ρ (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv ρ (‖x‖ ^ 2) := by
    rw [((hasDerivAt_id' (‖x‖ ^ 2)).fun_mul hρ.hasDerivAt).deriv, one_mul]
  refine ContinuousLinearMap.ext fun h ↦ ext_inner_right ℝ fun k ↦ ?_
  rw [sub_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    o.fderiv_circularFlow_apply hρ, o.fderiv_circularFlow_apply hρ, hB]
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_rightAngleRotation_left,
    inner_rightAngleRotation_right]
  have h2 := o.inner_mul_areaForm_sub x h k
  rw [o.areaForm_swap h x]
  linear_combination 2 * deriv ρ (‖x‖ ^ 2) * h2

/-- **The scalar vorticity of a circular flow** is `ω(x) = 2 B'(‖x‖²)` with `B(s) = s ρ(s)`. -/
theorem scalarVorticity_circularFlow {ρ : ℝ → ℝ} {x : E} (hρ : DifferentiableAt ℝ ρ (‖x‖ ^ 2)) :
    o.scalarVorticity (o.circularFlow ρ) x = 2 * deriv (fun s ↦ s * ρ s) (‖x‖ ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have h := congrArg (fun T : E →L[ℝ] E ↦ ⟪T e, J e⟫)
    (o.vorticity_eq_scalarVorticity_smul (o.circularFlow ρ) x)
  rw [vorticity_eq_fderiv_sub_adjoint, o.fderiv_circularFlow_sub_adjoint hρ] at h
  simpa [real_inner_smul_left, he] using h.symm

/-- **The flow of a circular flow.** Each point `x` turns about the origin at the constant angular
velocity `ρ(‖x‖²)`: the flow map from time `a` to time `t` is the rotation of `x` by the angle
`(t - a) ρ(‖x‖²)`. -/
theorem isFlowOn_circularFlow (ρ : ℝ → ℝ) (a b : ℝ) :
    IsFlowOn (fun _ : ℝ ↦ o.circularFlow ρ)
      (fun t x ↦ o.rotation (((t - a) * ρ (‖x‖ ^ 2) : ℝ) : Real.Angle) x) a b where
  initial x := by simp
  isIntegralCurveOn x t _ := by
    set c := ρ (‖x‖ ^ 2)
    have hθ : HasDerivAt (fun s : ℝ ↦ (s - a) * c) c t := by
      simpa using ((hasDerivAt_id t).sub_const a).mul_const c
    dsimp only
    rw [circularFlow_apply, LinearIsometryEquiv.norm_map]
    simp only [rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    refine ((hθ.cos.smul_const x).add (hθ.sin.smul_const (J x))).hasDerivWithinAt.congr_deriv ?_
    simp only [map_add, map_smul, rightAngleRotation_rightAngleRotation, smul_neg, c]
    module

/-- **The Laplacian of a circular flow.** With `B(s) = s ρ(s)`,
`Δu(x) = 4 B''(‖x‖²) J x = (8 ρ'(‖x‖²) + 4 ‖x‖² ρ''(‖x‖²)) J x`. -/
theorem laplacian_circularFlow {ρ : ℝ → ℝ} {x : E} (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    Δ (o.circularFlow ρ) x = (4 * deriv (deriv fun s ↦ s * ρ s) (‖x‖ ^ 2)) • J x := by
  -- The second derivative of the circulation function `B(s) = s ρ(s)` is `2 ρ' + s ρ''`.
  have hB : deriv (deriv fun r ↦ r * ρ r) (‖x‖ ^ 2) =
      2 * deriv ρ (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) := by
    have heq : deriv (fun r ↦ r * ρ r) =ᶠ[nhds (‖x‖ ^ 2)] fun r ↦ ρ r + r * deriv ρ r :=
      (hρ.eventually_differentiableAt (by norm_num)).mono fun r hr ↦ by
        rw [((hasDerivAt_id' r).fun_mul hr.hasDerivAt).deriv, one_mul]
    rw [heq.deriv_eq, ((hρ.differentiableAt (by norm_num)).hasDerivAt.fun_add
      ((hasDerivAt_id' _).fun_mul hρ.differentiableAt_deriv_two.hasDerivAt)).deriv]
    ring
  set Jc : E →L[ℝ] E := (o.rightAngleRotation.toContinuousLinearEquiv : E →L[ℝ] E)
  have hf : ContDiffAt ℝ 2 (fun y : E ↦ ρ (‖y‖ ^ 2)) x :=
    hρ.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hgradf : ∇ (fun y : E ↦ ρ (‖y‖ ^ 2)) x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hρ.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x
      ((hasFDerivAt_id x).norm_sq)).congr_fderiv ?_
    ext h
    simp [mul_comm, mul_left_comm]
  have hfun : o.circularFlow ρ = fun y ↦ ρ (‖y‖ ^ 2) • Jc y := by
    funext y
    simp [Jc, circularFlow_apply]
  rw [hfun, hf.laplacian_fun_smul Jc.contDiff.contDiffAt, congrFun Jc.laplacian x, Jc.fderiv,
    hgradf, hρ.laplacian_comp_norm_sq, hB, (Fact.out : Module.finrank ℝ E = 2)]
  simp only [Jc, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Pi.zero_apply, smul_zero, zero_add, map_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

end Orientation
