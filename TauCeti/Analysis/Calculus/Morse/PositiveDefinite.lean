/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Positive definite Hessians

In finite dimension, an injective second derivative at a differentiable critical point
ensures differentiability on a punctured neighbourhood and gives a second-order Taylor
expansion. A positive definite Hessian also gives local quadratic growth.
-/

public section

open Asymptotics Filter Real
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive definite Hessian quadratic form at `x₀` makes the second derivative
`fderiv ℝ (fderiv ℝ phi) x₀` injective. -/
theorem _root_.QuadraticMap.PosDef.injective_fderiv_fderiv {phi : E → ℝ} {x₀ : E}
    (hH : (hessianQuadraticForm phi x₀).PosDef) :
    Function.Injective (fderiv ℝ (fderiv ℝ phi) x₀) :=
  (ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective _).mp
    (LinearMap.BilinForm.separatingLeft_of_anisotropic fun v hv =>
      hH.anisotropic v (by simpa [hessianQuadraticForm_apply] using hv))

/-- A positive definite Hessian quadratic form on a finite-dimensional space is coercive. -/
theorem _root_.QuadraticMap.PosDef.exists_pos_mul_norm_sq_le_fderiv_fderiv
    [FiniteDimensional ℝ E] {phi : E → ℝ} {x₀ : E}
    (hH : (hessianQuadraticForm phi x₀).PosDef) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ phi) x₀ v v := by
  have hcont : Continuous (hessianQuadraticForm phi x₀) :=
    (continuous_congr (hessianQuadraticForm_apply phi x₀)).2 (by fun_prop)
  obtain ⟨c, hc, hcQ⟩ := hH.anisotropic.exists_pos_mul_norm_sq_le hcont
  refine ⟨c, hc, fun v => ?_⟩
  rw [← hessianQuadraticForm_apply, ← abs_of_nonneg (hH.nonneg v), ← Real.norm_eq_abs]
  exact hcQ v

/-- **The second-order Taylor expansion at a nondegenerate critical point.** If `phi` is
differentiable at `x₀` and its second derivative there is injective, then
`phi x = phi x₀ + ½ D²phi(x₀) (x - x₀) (x - x₀) + o(‖x - x₀‖²)`. Near `x₀` the derivative of `phi`
is nonzero off `x₀`, so `phi` is differentiable there. -/
theorem _root_.DifferentiableAt.isLittleO_sub_taylor_two_of_injective_fderiv_fderiv
    [FiniteDimensional ℝ E] {phi : E → ℝ} {x₀ : E}
    (hphi : DifferentiableAt ℝ phi x₀) (hcrit : fderiv ℝ phi x₀ = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ phi) x₀)) :
    (fun x => phi x - phi x₀ - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ phi) x₀ (x - x₀) (x - x₀))
      =o[𝓝 x₀] fun x => ‖x - x₀‖ ^ 2 := by
  have hA := (differentiableAt_of_fderiv_injective hinj).hasFDerivAt
  obtain ⟨K, _, hK⟩ :=
    (fderiv ℝ (fderiv ℝ phi) x₀).toLinearMap.injective_iff_antilipschitz.mp hinj
  have hne := hA.eventually_ne (c := 0) ⟨K, hK⟩
  have hd : ∀ᶠ y in 𝓝 x₀, HasFDerivAt phi (fderiv ℝ phi y) y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hne] with y hy
    rcases eq_or_ne y x₀ with rfl | h
    · exact hphi.hasFDerivAt
    · exact (differentiableAt_of_fderiv_ne_zero (hy h)).hasFDerivAt
  simpa [hcrit] using isLittleO_sub_taylor_two_of_hasFDerivAt hd hA

/-- At a critical point `x₀` where `phi` is differentiable with injective second
derivative, the increments of `phi` on the scale `1 / √λ`, multiplied by `λ`, converge to half the
Hessian quadratic form. -/
theorem _root_.DifferentiableAt.tendsto_mul_sub_inv_sqrt_smul_of_injective_fderiv_fderiv
    [FiniteDimensional ℝ E] {phi : E → ℝ} {x₀ : E}
    (hphi : DifferentiableAt ℝ phi x₀) (hcrit : fderiv ℝ phi x₀ = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ phi) x₀)) (v : E) :
    Tendsto (fun lam : ℝ => lam * (phi (x₀ + (√lam)⁻¹ • v) - phi x₀)) atTop
      (𝓝 (hessianQuadraticForm phi x₀ v / 2)) := by
  have hs : Tendsto (fun lam : ℝ => x₀ + (√lam)⁻¹ • v) atTop (𝓝 x₀) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).smul_const v).const_add x₀
  -- `λ` times the Taylor remainder is `o(‖v‖²)`.
  have hO : (fun lam : ℝ => lam * ‖x₀ + (√lam)⁻¹ • v - x₀‖ ^ 2) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound (‖v‖ ^ 2) ?_
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    rw [add_sub_cancel_left, norm_inv_sqrt_smul_sq hlam.le, mul_div_cancel₀ _ hlam.ne', norm_one,
      mul_one, norm_pow, norm_norm]
  have hR := ((isBigO_refl (fun lam : ℝ => lam) atTop).mul_isLittleO
    ((hphi.isLittleO_sub_taylor_two_of_injective_fderiv_fderiv hcrit hinj).comp_tendsto hs))
    |>.trans_isBigO hO
  rw [isLittleO_one_iff] at hR
  refine (zero_add (hessianQuadraticForm phi x₀ v / 2) ▸ hR.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have hsq : lam * ((√lam)⁻¹ * (√lam)⁻¹) = 1 := by
    rw [← mul_inv, mul_self_sqrt hlam.le, mul_inv_cancel₀ hlam.ne']
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, smul_apply, smul_eq_mul,
    hessianQuadraticForm_apply]
  linear_combination (-(fderiv ℝ (fderiv ℝ phi) x₀ v v) / 2) * hsq

/-- At a critical point `x₀` where `phi` is differentiable with positive definite Hessian quadratic
form, `phi` has quadratic growth: `phi x₀ + σ ‖x - x₀‖² ≤ phi x` near `x₀` for some `σ > 0`. -/
theorem _root_.DifferentiableAt.exists_quadratic_growth_of_posDef [FiniteDimensional ℝ E]
    {phi : E → ℝ} {x₀ : E}
    (hphi : DifferentiableAt ℝ phi x₀) (hcrit : fderiv ℝ phi x₀ = 0)
    (hH : (hessianQuadraticForm phi x₀).PosDef) :
    ∃ σ > 0, ∀ᶠ x in 𝓝 x₀, phi x₀ + σ * ‖x - x₀‖ ^ 2 ≤ phi x := by
  obtain ⟨c, hc, hcQ⟩ := hH.exists_pos_mul_norm_sq_le_fderiv_fderiv
  refine ⟨c / 4, by positivity, ?_⟩
  have hR := hphi.isLittleO_sub_taylor_two_of_injective_fderiv_fderiv hcrit
    hH.injective_fderiv_fderiv
  filter_upwards [hR.bound (by positivity : 0 < c / 4)] with x hx
  have hQ := hcQ (x - x₀)
  rw [Real.norm_eq_abs, norm_pow, norm_norm, smul_eq_mul] at hx
  linarith [neg_abs_le (phi x - phi x₀ - 2⁻¹ * fderiv ℝ (fderiv ℝ phi) x₀ (x - x₀) (x - x₀))]

end TauCeti
