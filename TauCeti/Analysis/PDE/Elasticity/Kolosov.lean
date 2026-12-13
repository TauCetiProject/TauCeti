/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Kolosov's formulas

Identify `ℝ²` with `ℂ` and a plane displacement field `u = (u₁, u₂)` with `u₁ + iu₂ : ℂ → ℂ`. Its
divergence is `TauCeti.planeDiv u = ∂₁u₁ + ∂₂u₂`, and the plane Lamé operator with Lamé constants
`λ`, `μ` is `TauCeti.planeLameOperator λ μ u = μΔu + (λ + μ)∇ div u`, with the Laplacian
`Δu = ∂₁₁u + ∂₂₂u` and the gradient `∇ div u = ∂₁ div u + i ∂₂ div u` written through real
derivatives.

**Kolosov's formulas** (`TauCeti.planeLameOperator_kolosov`): for `λ + μ ≠ 0` (in elasticity
`μ > 0` and `λ + μ > 0`), `κ = (λ + 3μ)/(λ + μ)` and holomorphic `φ`, `ψ` on an open set `Ω`, the
displacement `2μ(u₁ + iu₂) = κφ(z) − z conj(φ′(z)) − conj(ψ(z))` solves the homogeneous plane Lamé
system on `Ω`.

The proof goes through the Wirtinger form of the operator
(`TauCeti.planeLameOperator_eq_of_fderiv_eq`): if near `z` the real derivative of `u` is
`v ↦ A v + B conj v`, and `DA(z) v = a₁ v + a₂ conj v`, `DB(z) v = b₁ v + b₂ conj v`, then
`Δu(z) = 2a₂ + 2b₁` and `∇ div u(z) = 2 conj a₁ + 2a₂`, since `div u = 2 Re A` near `z`. For
Kolosov's displacement `2μA = κφ′ − conj φ′` and `2μB = −(z conj φ'' + conj ψ′)`, so
`2μa₁ = κφ''` and `2μa₂ = 2μb₁ = −conj φ''`, and the operator is
`−2 conj φ'' + (λ + μ)(κ − 1) conj φ'' / μ = 0`.

## Main definitions

* `TauCeti.planeDiv u`: the divergence of a plane vector field.
* `TauCeti.planeLameOperator λ μ u`: the plane Lamé operator `μΔu + (λ + μ)∇ div u`.

## Main statements

* `TauCeti.planeLameOperator_eq_of_fderiv_eq`: the Lamé operator in Wirtinger form.
* `TauCeti.planeLameOperator_kolosov`: Kolosov's formulas solve the plane Lamé system.

## References

* N. I. Muskhelishvili, *Some Basic Problems of the Mathematical Theory of Elasticity*,
  Noordhoff, 1953, Chapter 5, §§ 32–33.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology

namespace TauCeti

/-- The divergence `∂₁u₁ + ∂₂u₂` of a plane vector field `u = u₁ + iu₂ : ℂ → ℂ`. -/
def planeDiv (u : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ u z 1).re + (fderiv ℝ u z I).im

/-- The plane Lamé operator `μΔu + (λ + μ)∇ div u` of `u = u₁ + iu₂ : ℂ → ℂ`, with values in
`ℂ = ℝ²`. -/
def planeLameOperator (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  mu * (iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]) +
    (lam + mu) * ((fderiv ℝ (planeDiv u) z 1 : ℂ) + I * (fderiv ℝ (planeDiv u) z I : ℂ))

/-- A complex derivative `g'` gives the real derivative `v ↦ g' v`. -/
private theorem hasFDerivAt_real_of_hasDerivAt {g : ℂ → ℂ} {g' w : ℂ} (h : HasDerivAt g g' w) :
    HasFDerivAt g (g' • ContinuousLinearMap.id ℝ ℂ) w := by
  convert h.hasFDerivAt.restrictScalars ℝ using 1
  ext v
  simp [mul_comm]

/-- **The plane Lamé operator in Wirtinger form.** Suppose that near `z` the real derivative of `u`
is `v ↦ A w v + B w conj v`, where `A` and `B` are real differentiable at `z` with
`DA(z) v = a₁ v + a₂ conj v` and `DB(z) v = b₁ v + b₂ conj v`. Then `Δu(z) = 2 a₂ + 2 b₁`,
`∂₁ div u + i ∂₂ div u = 2 conj a₁ + 2 a₂`, and the plane Lamé operator is
`μ (2 a₂ + 2 b₁) + (λ + μ) (2 conj a₁ + 2 a₂)`. -/
theorem planeLameOperator_eq_of_fderiv_eq (lam mu : ℝ) {u A B : ℂ → ℂ} {z a₁ a₂ b₁ b₂ : ℂ}
    (hAB : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ u w v = A w * v + B w * conj v)
    (hA : HasFDerivAt A ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z)
    (hB : HasFDerivAt B ((b₁ • ContinuousLinearMap.id ℝ ℂ) +
      b₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z) :
    planeLameOperator lam mu u z =
      mu * (2 * a₂ + 2 * b₁) + (lam + mu) * (2 * conj a₁ + 2 * a₂) := by
  -- near `z`, `Du(w) = A w • id + B w • conj`, which is differentiable at `z`
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hA.differentiableAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      (hB.differentiableAt.smul_const (Complex.conjCLE : ℂ →L[ℝ] ℂ)) |>.congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ ContinuousLinearMap.ext fun v ↦ by simp [hw v])
  -- second derivatives along `v`
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 u z ![v, v] =
      (a₁ * v + a₂ * conj v) * v + (b₁ * v + b₂ * conj v) * conj v := by
    have e₁ := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt)
    have e₂ : HasFDerivAt (fun w ↦ fderiv ℝ u w v) _ z :=
      ((hA.mul_const v).add (hB.mul_const (conj v))).congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ hw v)
    rw [iteratedFDeriv_two_apply]
    have := congrArg (fun L ↦ L v) (e₁.unique e₂)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, conjCAE_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
    rw [this]
    ring
  -- the divergence is `2 Re A` near `z`
  have hdiv : HasFDerivAt (planeDiv u) ((2 : ℝ) • (reCLM.comp ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)))) z := by
    refine ((reCLM.hasFDerivAt.comp z hA).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (hAB.mono fun w hw ↦ ?_)
    simp only [planeDiv, hw]
    simp
    ring
  rw [planeLameOperator, h2, h2, hdiv.fderiv]
  apply Complex.ext <;>
  simp only [mul_one, map_one, conj_I, mul_neg, ContinuousLinearMap.comp_add, smul_add, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    reCLM_apply, ContinuousLinearEquiv.coe_coe, ContinuousAlgEquiv.coeCLE_apply, conjCAE_apply,
    ofReal_add, ofReal_mul, ofReal_ofNat, mul_re, I_re, mul_zero, I_im, zero_sub, neg_re, neg_neg,
    ofReal_neg, add_re, ofReal_re, add_im, mul_im, add_zero, neg_im, neg_add_rev, ofReal_im,
    zero_mul, sub_zero, re_ofNat, im_ofNat, neg_zero, sub_self, one_mul, zero_add, conj_re,
    conj_im] <;>
  ring

/-- **Kolosov's formulas.** For `λ + μ ≠ 0` (in elasticity `μ > 0` and `λ + μ > 0`),
`κ = (λ + 3μ)/(λ + μ)` and holomorphic `φ`, `ψ` on an open set `Ω ⊆ ℂ`, the displacement `u` with
`2μ(u₁ + iu₂) = κφ(z) − z conj(φ′(z)) − conj(ψ(z))` solves the homogeneous plane Lamé system
`μΔu + (λ + μ)∇ div u = 0` on `Ω`. For `μ = 0` the displacement is `0` with Lean's division. -/
theorem planeLameOperator_kolosov {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam mu : ℝ}
    (hlam : lam + mu ≠ 0) {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) {z : ℂ} (hz : z ∈ Ω) :
    planeLameOperator lam mu (fun w => (((lam + 3 * mu) / (lam + mu) : ℝ) * φ w -
      w * conj (deriv φ w) - conj (ψ w)) / (2 * (mu : ℂ))) z = 0 := by
  set κ : ℂ := (((lam + 3 * mu) / (lam + mu) : ℝ) : ℂ) with hκ
  have hφ1 := hφ.deriv hΩ
  have hφ2 := hφ1.deriv hΩ
  have hψ1 := hψ.deriv hΩ
  have hd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ Ω) :
      HasFDerivAt f (deriv f w • ContinuousLinearMap.id ℝ ℂ) w :=
    hasFDerivAt_real_of_hasDerivAt (hf.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt
  have hc {f : ℂ → ℂ} {w f' : ℂ} (h : HasFDerivAt f (f' • ContinuousLinearMap.id ℝ ℂ) w) :
      HasFDerivAt (fun x ↦ conj (f x)) (conj f' • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
    exact h.star.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  simp only [div_eq_inv_mul]
  set c : ℂ := (2 * (mu : ℂ))⁻¹
  rw [planeLameOperator_eq_of_fderiv_eq lam mu
    (A := fun w ↦ c * (κ * deriv φ w - conj (deriv φ w)))
    (B := fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w)))
    (a₁ := c * (κ * deriv (deriv φ) z)) (a₂ := c * -conj (deriv (deriv φ) z))
    (b₁ := c * -conj (deriv (deriv φ) z))
    (b₂ := c * -(z * conj (deriv (deriv (deriv φ)) z) + conj (deriv (deriv ψ) z)))]
  · have h2 : (lam : ℂ) + mu ≠ 0 := by exact_mod_cast hlam
    simp only [c, hκ, map_mul, map_inv₀, map_ofNat, conj_ofReal]
    simp only [ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat]
    rcases eq_or_ne (mu : ℂ) 0 with h1 | h1
    · simp [h1]
    field_simp
    ring
  · filter_upwards [hΩ.mem_nhds hz] with w hw v
    have H : HasFDerivAt (fun w ↦ c * (κ * φ w - w * conj (deriv φ w) - conj (ψ w))) _ w :=
      (((hd hφ hw).const_mul κ).fun_sub ((hasFDerivAt_id (𝕜 := ℝ) w).fun_mul
        (hc (hd hφ1 hw)))).fun_sub (hc (hd hψ hw)) |>.const_mul c
    rw [H.fderiv]
    simp
    ring
  · convert (((hd hφ1 hz).const_mul κ).fun_sub (hc (hd hφ1 hz))).const_mul c using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  · have H : HasFDerivAt (fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w))) _ z :=
      (((hasFDerivAt_id (𝕜 := ℝ) z).fun_mul (hc (hd hφ2 hz))).fun_add
        (hc (hd hψ1 hz))).fun_neg.const_mul c
    convert H using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring

end TauCeti
