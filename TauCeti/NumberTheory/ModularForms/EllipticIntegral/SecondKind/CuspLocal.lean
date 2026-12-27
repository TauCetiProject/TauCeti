/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EllipticIntegral.SecondKind.Theta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Normalized
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Calculus.EulerDeriv.Second
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativesAtZero
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.HeatEquation
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne
/-!
# The theta expressions for `K₀(λ/16)` and `E₀(λ/16)` near the cusp

This file proves that, on a neighbourhood of the cusp `i∞`,
  `K₀(λ(τ)/16) = θ₃(0|τ)²`  and  `E₀(λ(τ)/16) = (θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³`,

where `K₀`, `E₀` are the first- and second-kind series of
`TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Normalized`, `θ = q d/dq` is the Euler
operator in the nome and the right-hand side of the second identity is
`TauCeti.ModularForm.ellipticSecondKindTheta`. The second identity is the one stated by
Calegari, Dimitrov and Tang (§7.4.2). Both identities are local at the cusp: `λ/16` leaves the disc
of convergence `‖16 x‖ < 1` of the series elsewhere in the upper half-plane.
The proof works in the local parameter `q = e^{π i τ}` at the cusp. Let `X(q)` and `A(q)` be the
cusp functions of `λ/16` and `θ₃²`. Jacobi's formula on the positive imaginary axis identifies
`K₀ ∘ X` and `A` at points accumulating at `q = 0`; analyticity extends this to a germ identity.
Differentiating that germ and using the Euler derivative
`θ X = X (1 - 16 X) A²` gives the second identity from
`E₀(x) = (1 - 16 x) (K₀(x) + 2 x K₀′(x))`.

## Main results
* `TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction_qParam_two`: the width-two cusp Euler
  operator equals the nome derivative of a local germ representative.
* `TauCeti.ModularForm.eventually_ellipticFirstKindK0_modularLambda_div_sixteen`:
  `K₀(λ/16) = θ₃²` near the cusp.
* `TauCeti.ModularForm.eventually_ellipticSecondKindE0_modularLambda_div_sixteen`:
  `E₀(λ/16) = (θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³` near the cusp.

## References
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), no. 3, 627–702, §7.4.2 (arXiv:2109.09040v4, §7.4.2).
-/

public section
open Complex Filter
open scoped Topology Real UpperHalfPlane

namespace TauCeti.ModularForm
/-- The factor `h / (2 π i)` of the Euler operator at width `h = 2`. -/
private theorem two_div_two_pi_mul_I : ((2 : ℝ) : ℂ) / (2 * π * I) = (π * I)⁻¹ := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end TauCeti.ModularForm

namespace TauCeti.UpperHalfPlane
open _root_.UpperHalfPlane
open scoped Topology
/-- At width two, the Euler derivative of a periodic cusp function is the nome derivative
of any function representing its local germ. -/
theorem eulerDeriv_cuspFunction_qParam_two (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 2) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) :
    TauCeti.eulerDeriv (cuspFunction 2 f) (Function.Periodic.qParam 2 τ) = nomeDeriv g τ := by
  rw [eulerDeriv_cuspFunction_qParam (h := (2 : ℝ)) f hfper hfg, nomeDeriv_def]
  rw [TauCeti.ModularForm.two_div_two_pi_mul_I]

end TauCeti.UpperHalfPlane

namespace TauCeti.ModularForm

/-! ### The cusp functions of `λ/16` and `θ₃²` -/
/-- The cusp function `X` of `λ/16` of width `2`. -/
private noncomputable def lambdaCusp : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16)

private theorem taylorSeries_lambdaCusp :
    TauCeti.taylorSeries lambdaCusp 0 =
      modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ) := by
  simpa only [lambdaCusp] using
    (modularLambdaCoordinate_map_eq_qExpansion.trans
      (TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries
        analyticAt_cuspFunction_modularLambda_div_sixteen)).symm
private theorem analyticAt_lambdaCusp : AnalyticAt ℂ lambdaCusp 0 :=
  analyticAt_cuspFunction_modularLambda_div_sixteen

private theorem lambdaCusp_zero : lambdaCusp 0 = 0 := by
  have hc := congrArg (PowerSeries.coeff 0) taylorSeries_lambdaCusp
  rw [analyticAt_lambdaCusp.coeff_taylorSeries_eq_iteratedDeriv_div,
    PowerSeries.coeff_map, modularLambdaCoordinate_toPowerSeries] at hc
  simpa [PowerSeries.coeff_mul] using hc
private theorem tendsto_lambdaCusp : Tendsto lambdaCusp (𝓝 0) (𝓝 0) := by
  simpa only [lambdaCusp_zero] using analyticAt_lambdaCusp.continuousAt.tendsto

/-- The cusp function of `θ₃(0|·)` of width `2`. -/
private noncomputable def thetaThreeCusp : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ jacobiThetaThree 0 τ)
/-- The cusp function `A = (cusp function of θ₃)²` of `θ₃²`. -/
private noncomputable def thetaSquareCusp : ℂ → ℂ :=
  fun q ↦ thetaThreeCusp q ^ 2

private theorem analyticAt_thetaSquareCusp : AnalyticAt ℂ thetaSquareCusp 0 :=
  analyticAt_cuspFunction_jacobiThetaThree_zero.pow 2
private theorem thetaThreeCusp_comp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    thetaThreeCusp ∘ Function.Periodic.qParam 2 =ᶠ[𝓝 τ] fun z ↦ jacobiThetaThree 0 z :=
  UpperHalfPlane.cuspFunction_coe_comp_qParam_eventuallyEq two_ne_zero
    (fun z ↦ jacobiThetaThree 0 z)
    periodic_comp_ofComplex_jacobiThetaThree_zero hτ

private theorem thetaThreeCusp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    thetaThreeCusp (Function.Periodic.qParam 2 τ) = jacobiThetaThree 0 τ :=
  (thetaThreeCusp_comp_qParam hτ).self_of_nhds
private theorem thetaSquareCusp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSquareCusp (Function.Periodic.qParam 2 τ) = jacobiThetaThree 0 τ ^ 2 := by
  rw [thetaSquareCusp, thetaThreeCusp_qParam hτ]

private theorem periodic_comp_ofComplex_modularLambda_div_sixteen :
    Function.Periodic
      ((fun z : ℍ ↦ modularLambda z / 16) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by simp [UpperHalfPlane.coe_vadd, add_comm]
private theorem lambdaCusp_comp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    lambdaCusp ∘ Function.Periodic.qParam 2 =ᶠ[𝓝 τ] fun z ↦ modularLambda z / 16 :=
  UpperHalfPlane.cuspFunction_coe_comp_qParam_eventuallyEq two_ne_zero
    (fun z ↦ modularLambda z / 16) periodic_comp_ofComplex_modularLambda_div_sixteen hτ

private theorem lambdaCusp_qParam {τ : ℂ} (hτ : 0 < τ.im) :
    lambdaCusp (Function.Periodic.qParam 2 τ) = modularLambda τ / 16 :=
  (lambdaCusp_comp_qParam hτ).self_of_nhds
/-! ### The differential equations in the local parameter -/

/-- `θ` of the cusp function of `θ₃` is the Euler derivative of `θ₃`: `-θ₃′′(0)/4`. -/
private theorem thetaThreeCusp_euler {τ : ℂ} (hτ : 0 < τ.im) :
    Function.Periodic.qParam 2 τ * deriv thetaThreeCusp (Function.Periodic.qParam 2 τ) =
      -iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 4 := by
  rw [← smul_eq_mul, ← TauCeti.eulerDeriv_apply]
  rw [thetaThreeCusp, UpperHalfPlane.eulerDeriv_cuspFunction_qParam_two _
    (g := fun z ↦ jacobiThetaThree 0 z) periodic_comp_ofComplex_jacobiThetaThree_zero
    ((UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hτ).fun_comp fun z ↦ jacobiThetaThree 0 z),
    nomeDeriv_jacobiThetaThree_zero hτ.ne']
/-- `θ A = -θ₃ θ₃′′(0) / 2`. -/
private theorem thetaSquareCusp_euler {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    Function.Periodic.qParam 2 τ * deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      -jacobiThetaThree 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 2 := by
  have hd : deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      2 * thetaThreeCusp (Function.Periodic.qParam 2 τ) *
        deriv thetaThreeCusp (Function.Periodic.qParam 2 τ) := by
    unfold thetaSquareCusp
    simpa only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one] using
      (ha.differentiableAt.hasDerivAt.fun_pow 2).deriv
  rw [hd, thetaThreeCusp_qParam hτ]
  linear_combination 2 * jacobiThetaThree 0 τ * thetaThreeCusp_euler hτ
/-- `θ X = X (1 - 16 X) A²`, from the Euler derivative `θ λ = λ θ₄⁴` and `1 - λ = (θ₄/θ₃)⁴`. -/
private theorem lambdaCusp_euler {τ : ℂ} (hτ : 0 < τ.im) :
    Function.Periodic.qParam 2 τ * deriv lambdaCusp (Function.Periodic.qParam 2 τ) =
      lambdaCusp (Function.Periodic.qParam 2 τ) *
          (1 - 16 * lambdaCusp (Function.Periodic.qParam 2 τ)) *
        thetaSquareCusp (Function.Periodic.qParam 2 τ) ^ 2 := by
  have hd : deriv (fun z ↦ modularLambda z / 16) τ = deriv modularLambda τ / 16 :=
    ((differentiableAt_modularLambda hτ).hasDerivAt.div_const 16).deriv
  have h4 : (1 - modularLambda τ) * jacobiThetaThree 0 τ ^ 4 = jacobiThetaFour 0 τ ^ 4 := by
    rw [one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ]
    field_simp [jacobiThetaThree_zero_ne_zero hτ]
  rw [← smul_eq_mul, ← TauCeti.eulerDeriv_apply]
  rw [lambdaCusp_qParam hτ, thetaSquareCusp_qParam hτ, lambdaCusp,
    UpperHalfPlane.eulerDeriv_cuspFunction_qParam_two _
      (g := fun z ↦ modularLambda z / 16) periodic_comp_ofComplex_modularLambda_div_sixteen
      ((UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hτ).fun_comp
        fun z ↦ modularLambda z / 16), nomeDeriv_def, hd,
    mul_div_assoc', ← nomeDeriv_def, nomeDeriv_modularLambda hτ]
  linear_combination -(modularLambda τ / 16) * h4
/-! ### The identities near the cusp -/

private theorem tendsto_qParam_two : Tendsto (Function.Periodic.qParam 2) (comap im atTop) (𝓝 0) :=
  (Function.Periodic.qParam_tendsto two_pos).mono_right nhdsWithin_le_nhds
private theorem eventually_im_pos : ∀ᶠ τ : ℂ in comap im atTop, 0 < τ.im :=
  tendsto_comap.eventually (eventually_gt_atTop 0)

/-- Jacobi's formula on the imaginary axis extends analytically to the cusp germ. -/
private theorem ellipticFirstKindK0_comp_lambdaCusp :
    ellipticFirstKindK0 ∘ lambdaCusp =ᶠ[𝓝 (0 : ℂ)] thetaSquareCusp := by
  have hleft : AnalyticAt ℂ (ellipticFirstKindK0 ∘ lambdaCusp) 0 :=
    (analyticAt_ellipticFirstKindK0 (by simp [lambdaCusp_zero])).comp analyticAt_lambdaCusp
  apply (hleft.frequently_eq_iff_eventually_eq analyticAt_thetaSquareCusp).mp
  have him : Tendsto (fun t : ℝ ↦ I * (t : ℂ)) atTop (comap im atTop) := by
    rw [tendsto_comap_iff]
    have hfun : im ∘ (fun t : ℝ ↦ I * (t : ℂ)) = id := by
      funext t
      simp
    rw [hfun]
    exact tendsto_id
  apply (tendsto_nhdsWithin_iff.2 ⟨tendsto_qParam_two.comp him,
    .of_forall fun t ↦ Function.Periodic.qParam_ne_zero _⟩).frequently
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  simp only [Function.comp_apply]
  rw [lambdaCusp_qParam hτ, thetaSquareCusp_qParam hτ,
    modularLambda_eq_thetaModulus_sq hτ, ellipticFirstKindK0_apply]
  have hk : (thetaModulus (I * t)).re ^ 2 < 1 := by
    nlinarith [thetaModulus_I_mul_re_pos ht, Real.thetaModulus_I_mul_re_lt_one t]
  have hK := congrArg Complex.ofReal (Real.legendreK_eq_ordinaryHypergeometric hk)
  push_cast at hK
  rw [Real.ofReal_re_thetaModulus_I_mul] at hK
  have hJ := (legendreK_thetaModulus ht).1
  rw [hK] at hJ
  field_simp at hJ ⊢
  exact hJ

/-- **The first-kind theta identity near the cusp**: `K₀(λ(τ)/16) = θ₃(0|τ)²` on a neighbourhood
of `i∞`. -/
theorem eventually_ellipticFirstKindK0_modularLambda_div_sixteen :
    ∀ᶠ τ : ℂ in comap im atTop,
      ellipticFirstKindK0 (modularLambda τ / 16) = jacobiThetaThree 0 τ ^ 2 := by
  filter_upwards [tendsto_qParam_two.eventually ellipticFirstKindK0_comp_lambdaCusp,
    eventually_im_pos] with τ hK hτ
  simpa only [Function.comp_apply, lambdaCusp_qParam hτ, thetaSquareCusp_qParam hτ] using hK
/-- The cusp germ identity gives both its value and its differentiated chain rule. -/
private theorem ellipticFirstKindK0_cusp_transport {q : ℂ}
    (hK : ellipticFirstKindK0 ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp)
    (hX : AnalyticAt ℂ lambdaCusp q) (hF : AnalyticAt ℂ ellipticFirstKindK0 (lambdaCusp q)) :
    ellipticFirstKindK0 (lambdaCusp q) = thetaSquareCusp q ∧
      deriv thetaSquareCusp q = deriv ellipticFirstKindK0 (lambdaCusp q) * deriv lambdaCusp q := by
  refine ⟨hK.self_of_nhds, ?_⟩
  rw [← hK.deriv_eq]
  exact (hF.differentiableAt.hasDerivAt.comp q hX.differentiableAt.hasDerivAt).deriv

/-- The second-kind identity at a point `τ` where `K₀(X(q)) = A(q)` and
`A′(q) = K₀′(X(q)) X′(q)`, `q = 𝕢 2 τ`. -/
private theorem ellipticSecondKindE0_eq_theta_of_cusp_data {τ : ℂ} (hτ : 0 < τ.im)
    (hsmall : ‖16 * lambdaCusp (Function.Periodic.qParam 2 τ)‖ < 1)
    (hTanal : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ))
    (hKval : ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) =
      thetaSquareCusp (Function.Periodic.qParam 2 τ))
    (hchain : deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) *
        deriv lambdaCusp (Function.Periodic.qParam 2 τ)) :
    ellipticSecondKindE0 (modularLambda τ / 16) = ellipticSecondKindTheta τ := by
  have hT0 := jacobiThetaThree_zero_ne_zero hτ
  have hAe : Function.Periodic.qParam 2 τ * deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) =
      2 * jacobiThetaThree 0 τ * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ := by
    rw [thetaSquareCusp_euler hτ hTanal, nomeDeriv_jacobiThetaThree_zero hτ.ne']
    ring
  -- `X (1 - 16 X) θ₃⁴ K₀′(X) = θ A = 2 θ₃ θ θ₃`, by the chain rule and `θ X = X (1 - 16 X) A²`
  have hcore : lambdaCusp (Function.Periodic.qParam 2 τ) *
      (1 - 16 * lambdaCusp (Function.Periodic.qParam 2 τ)) * jacobiThetaThree 0 τ ^ 3 *
        deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) =
      2 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ := by
    apply mul_left_cancel₀ hT0
    calc
      _ = deriv ellipticFirstKindK0 (lambdaCusp (Function.Periodic.qParam 2 τ)) *
          (Function.Periodic.qParam 2 τ * deriv lambdaCusp (Function.Periodic.qParam 2 τ)) := by
        rw [lambdaCusp_euler hτ, thetaSquareCusp_qParam hτ]
        ring
      _ = Function.Periodic.qParam 2 τ * deriv thetaSquareCusp (Function.Periodic.qParam 2 τ) := by
        rw [hchain]
        ring
      _ = _ := by
        rw [hAe]
        ring
  -- then `E₀(X) = (1 - 16 X) (K₀(X) + 2 X K₀′(X))` is the theta expression
  rw [← lambdaCusp_qParam hτ, ellipticSecondKindE0_eq_one_sub_mul_add_deriv hsmall,
    ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_nomeDeriv_div τ, hKval,
    thetaSquareCusp_qParam hτ,
    show modularLambda τ = 16 * lambdaCusp (Function.Periodic.qParam 2 τ) by
      rw [lambdaCusp_qParam hτ]; ring]
  field_simp
  linear_combination 2 * hcore
/-- **The second-kind theta identity near the cusp**: on a neighbourhood of `i∞`,
`E₀(λ(τ)/16) = (θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³`, the identity of Calegari–Dimitrov–Tang (§7.4.2). -/
theorem eventually_ellipticSecondKindE0_modularLambda_div_sixteen :
    ∀ᶠ τ : ℂ in comap im atTop,
      ellipticSecondKindE0 (modularLambda τ / 16) = ellipticSecondKindTheta τ := by
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℂ), ‖16 * x‖ < 1 :=
    ((continuous_const.mul continuous_id').norm.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [tendsto_qParam_two.eventually
      ellipticFirstKindK0_comp_lambdaCusp.eventuallyEq_nhds,
    (tendsto_lambdaCusp.comp tendsto_qParam_two).eventually hsmall,
    tendsto_qParam_two.eventually
      analyticAt_cuspFunction_jacobiThetaThree_zero.eventually_analyticAt,
    tendsto_qParam_two.eventually
      analyticAt_cuspFunction_modularLambda_div_sixteen.eventually_analyticAt,
    eventually_im_pos]
    with τ hK hsmallτ hTanal hXanal hτ
  obtain ⟨hKval, hchain⟩ := ellipticFirstKindK0_cusp_transport hK hXanal
    (analyticAt_ellipticFirstKindK0 hsmallτ)
  exact ellipticSecondKindE0_eq_theta_of_cusp_data hτ hsmallτ hTanal hKval hchain

end TauCeti.ModularForm
