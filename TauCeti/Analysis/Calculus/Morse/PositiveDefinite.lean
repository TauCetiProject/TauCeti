/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Positive definite Hessians

Let `Q` be the Hessian quadratic form of `φ` at `x₀`.

## Main results

* `QuadraticMap.Anisotropic.injective_fderiv_fderiv` shows that anisotropy of `Q` implies
  injectivity of the second derivative.
* `QuadraticMap.PosDef.exists_pos_mul_norm_sq_le_fderiv_fderiv` gives the coercive bound
  `c * ‖v‖² ≤ Q(v)` for some `c > 0` when `Q` is positive definite in finite dimension.

In finite dimension, the following two results at a differentiable critical point are used in
Laplace's method at an interior minimum. Both use the Taylor expansion from
`TauCeti.Analysis.Calculus.SecondOrderExpansion`.

* `DifferentiableAt.tendsto_mul_sub_inv_sqrt_smul_of_injective_fderiv_fderiv` shows that
  `λ (φ(x₀ + v/√λ) - φ(x₀)) → Q(v)/2` as `λ → ∞` when the second derivative is injective.
* `DifferentiableAt.exists_quadratic_growth_of_posDef` gives a local lower bound
  `φ(x₀) + σ ‖x - x₀‖² ≤ φ(x)` for some `σ > 0` when `Q` is positive definite.
-/

public section

open Asymptotics Filter Real
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An anisotropic Hessian quadratic form at `x₀` makes the second derivative
`fderiv ℝ (fderiv ℝ phi) x₀` injective. -/
theorem _root_.QuadraticMap.Anisotropic.injective_fderiv_fderiv {phi : E → ℝ} {x₀ : E}
    (hH : (hessianQuadraticForm phi x₀).Anisotropic) :
    Function.Injective (fderiv ℝ (fderiv ℝ phi) x₀) :=
  (ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective _).mp
    (LinearMap.BilinForm.separatingLeft_of_anisotropic fun v hv =>
      hH v (by simpa [hessianQuadraticForm_apply] using hv))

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
    ((hphi.isLittleO_sub_taylor_two_of_injective_fderiv_fderiv hinj).comp_tendsto hs))
    |>.trans_isBigO hO
  rw [isLittleO_one_iff] at hR
  refine (zero_add (hessianQuadraticForm phi x₀ v / 2) ▸ hR.add_const _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have hsq : lam * ((√lam)⁻¹ * (√lam)⁻¹) = 1 := by
    rw [← mul_inv, mul_self_sqrt hlam.le, mul_inv_cancel₀ hlam.ne']
  simp only [hcrit, zero_apply, sub_zero, Function.comp_apply,
    add_sub_cancel_left, map_smul, smul_apply, smul_eq_mul,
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
  have hR := hphi.isLittleO_sub_taylor_two_of_injective_fderiv_fderiv
    hH.anisotropic.injective_fderiv_fderiv
  filter_upwards [hR.bound (by positivity : 0 < c / 4)] with x hx
  have hQ := hcQ (x - x₀)
  rw [hcrit, zero_apply, sub_zero, Real.norm_eq_abs, norm_pow,
    norm_norm, smul_eq_mul] at hx
  linarith [neg_abs_le (phi x - phi x₀ - 2⁻¹ * fderiv ℝ (fderiv ℝ phi) x₀ (x - x₀) (x - x₀))]

end TauCeti
