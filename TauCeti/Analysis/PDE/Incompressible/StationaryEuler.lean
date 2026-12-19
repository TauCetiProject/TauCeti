/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stationary Euler flows: Bernoulli pressure and viscous decay

This file gives two ways to produce pointwise solutions of the momentum equations of fluid
dynamics. All results concern the momentum equations only: a solution of the incompressible Euler
or Navier–Stokes equations must in addition satisfy `div u = 0`.

* If the antisymmetric part of `∇u` annihilates `u`, then `(u·∇)u = (∇u)† u = ∇(‖u‖² / 2)`, so `u`
  with the pressure `p = −‖u‖² / 2` satisfies `(u·∇)u + ∇p = 0`
  (`TauCeti.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero`). In dimension three the
  hypothesis says that the vorticity is parallel to `u`, as for irrotational flows and Beltrami
  flows. Self-adjoint linear fields are a special case
  (`ContinuousLinearMap.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero`).
* If `(u, p)` satisfies `(u·∇)u + ∇p = 0` and `Δu = −μ u`, then `(e^{−νμt} u, e^{−2νμt} p)`
  satisfies the Navier–Stokes momentum equation with viscosity `ν`
  (`TauCeti.deriv_add_fderiv_add_gradient_eq_smul_laplacian_of_laplacian_eq_neg_smul`).

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapters 1 and 2.
-/

public section

open Real
open scoped Gradient Laplacian

namespace TauCeti

section Bernoulli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Bernoulli pressure for a vanishing Lamb vector.** If the antisymmetric part of the
derivative of `u` annihilates `u x`, that is `∇u (u x) = (∇u)† (u x)`, then the velocity `u`
with the pressure `p y = −‖u y‖² / 2` satisfies the stationary Euler momentum equation
`(u·∇)u + ∇p = 0` at `x`: in general `∇(‖u‖² / 2) = (∇u)† u`. Incompressibility `div u = 0` is
neither assumed nor concluded. -/
theorem fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x)
    (h : fderiv ℝ u x (u x) = ContinuousLinearMap.adjoint (fderiv ℝ u x) (u x)) :
    fderiv ℝ u x (u x) + ∇ (fun y ↦ -(‖u y‖ ^ 2 / 2)) x = 0 := by
  have hp : HasGradientAt (fun y ↦ -(‖u y‖ ^ 2 / 2))
      (-ContinuousLinearMap.adjoint (fderiv ℝ u x) (u x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hu.hasFDerivAt.norm_sq.const_mul (-(1 / 2) : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by ring)).congr_fderiv ?_
    ext k
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hp.gradient, h, add_neg_cancel]

/-- **Irrotational linear flows satisfy the Euler momentum equation.** A self-adjoint linear
velocity field `u = L`, with pressure `p y = −‖L y‖² / 2`, satisfies the stationary Euler momentum
equation `(u·∇)u + ∇p = 0` everywhere: `(u·∇)u = L (L x) = L† (L x) = −∇p`. In finite dimension
the flow is moreover incompressible exactly when `L` has trace zero. -/
theorem _root_.ContinuousLinearMap.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero
    (L : E →L[ℝ] E) (hL : IsSelfAdjoint L) (x : E) :
    fderiv ℝ L x (L x) + ∇ (fun y ↦ -(‖L y‖ ^ 2 / 2)) x = 0 :=
  TauCeti.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero L.differentiableAt
    (by rw [L.fderiv, hL.adjoint_eq])

end Bernoulli

section Decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Viscous decay of Laplacian eigenfields.** Suppose that `(u, p)` satisfies the stationary
Euler momentum equation `(u·∇)u + ∇p = 0` at `x` and that `Δu = −μ u` at `x`.
Then for every viscosity `ν` the velocity `U t = e^{−νμt} u` with pressure `P t = e^{−2νμt} p`
satisfies the Navier–Stokes momentum equation `∂ₜU + (U·∇)U + ∇P = νΔU` at `(t, x)`. -/
theorem deriv_add_fderiv_add_gradient_eq_smul_laplacian_of_laplacian_eq_neg_smul
    {u : E → E} {p : E → ℝ} {x : E} {μ : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hE : fderiv ℝ u x (u x) + ∇ p x = 0) (hΔ : Δ u x = -μ • u x) (ν t : ℝ) :
    deriv (fun s ↦ exp (-(ν * μ * s)) • u x) t +
        fderiv ℝ (fun y ↦ exp (-(ν * μ * t)) • u y) x (exp (-(ν * μ * t)) • u x) +
        ∇ (fun y ↦ exp (-(2 * ν * μ * t)) * p y) x =
      ν • Δ (fun y ↦ exp (-(ν * μ * t)) • u y) x := by
  set c := exp (-(ν * μ * t))
  have hd : deriv (fun s ↦ exp (-(ν * μ * s)) • u x) t = (-(ν * μ) * c) • u x := by
    have h : HasDerivAt (fun s : ℝ ↦ -(ν * μ * s)) (-(ν * μ)) t :=
      ((hasDerivAt_id t).const_mul (ν * μ)).neg.congr_deriv (by simp)
    rw [(h.exp.smul_const (u x)).deriv, mul_comm]
  have hc : exp (-(2 * ν * μ * t)) = c * c := by
    rw [← exp_add]
    ring_nf
  have hF : fderiv ℝ (fun y ↦ c • u y) x = c • fderiv ℝ u x :=
    congrFun (fderiv_const_smul_field (f := u) c) x
  have hG : ∇ (fun y ↦ c * c * p y) x = (c * c) • ∇ p x := gradient_const_smul (f := p) (c * c)
  have hL : Δ (fun y ↦ c • u y) x = c • Δ u x := InnerProductSpace.laplacian_smul c hu
  rw [hd, hF, hc, hG, hL, hΔ, smul_apply, map_smul,
    eq_neg_of_add_eq_zero_left hE]
  module

end Decay

end TauCeti
