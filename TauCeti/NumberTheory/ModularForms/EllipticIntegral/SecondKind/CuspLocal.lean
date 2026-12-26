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
cusp functions of `λ/16` and `θ₃²`. By the Euler derivative of `λ`, the heat equation and the
relation for the fourth derivative of `θ₃` at `0`, they satisfy

  `θ X = X (1 - 16 X) A²`  and  `A θ² A = 2 (θ A)² + 4 X (1 - 16 X) A⁶`
with `θ = q d/dq`. Since `X(q) = q + O(q²)`, `X` has an analytic local inverse, and the second
equation transports to Gauss's equation with parameters `(1/2, 1/2; 1)` for `A ∘ X⁻¹` in the
variable `16 x`. Gauss's equation has a unique solution analytic at `0` with value `1`, which
gives `A ∘ X⁻¹ = K₀`. The second identity then follows from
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
private theorem deriv_lambdaCusp_zero : deriv lambdaCusp 0 = 1 := by
  have hc := congrArg (PowerSeries.coeff 1) taylorSeries_lambdaCusp
  rw [analyticAt_lambdaCusp.coeff_taylorSeries_eq_iteratedDeriv_div] at hc
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hc
  rw [PowerSeries.coeff_map, modularLambdaCoordinate_toPowerSeries] at hc
  simpa using hc

private theorem tendsto_lambdaCusp : Tendsto lambdaCusp (𝓝 0) (𝓝 0) := by
  simpa only [lambdaCusp_zero] using analyticAt_lambdaCusp.continuousAt.tendsto
/-- The analytic local inverse of `X` at `0`, which exists since `X′(0) = 1`. -/
private noncomputable def lambdaCuspInverse : ℂ → ℂ :=
  analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.localInverse
    lambdaCusp (deriv lambdaCusp 0) 0 (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem analyticAt_lambdaCuspInverse : AnalyticAt ℂ lambdaCuspInverse 0 := by
  rw [show (0 : ℂ) = lambdaCusp 0 from lambdaCusp_zero.symm]
  exact analyticAt_cuspFunction_modularLambda_div_sixteen.analyticAt_localInverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)
private theorem lambdaCusp_comp_inverse : lambdaCusp ∘ lambdaCuspInverse =ᶠ[𝓝 0] id := by
  rw [show (0 : ℂ) = lambdaCusp 0 from lambdaCusp_zero.symm]
  exact analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.eventually_right_inverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)

private theorem lambdaCusp_inverse_comp : lambdaCuspInverse ∘ lambdaCusp =ᶠ[𝓝 0] id :=
  analyticAt_cuspFunction_modularLambda_div_sixteen.hasStrictDerivAt.eventually_left_inverse
    (deriv_lambdaCusp_zero ▸ one_ne_zero)
private theorem lambdaCuspInverse_zero : lambdaCuspInverse 0 = 0 := by
  simpa only [Function.comp_apply, lambdaCusp_zero, id_eq] using
    lambdaCusp_inverse_comp.self_of_nhds

/-- The cusp function of `θ₃(0|·)` of width `2`. -/
private noncomputable def thetaThreeCusp : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ jacobiThetaThree 0 τ)
/-- The cusp function `A = (cusp function of θ₃)²` of `θ₃²`. -/
private noncomputable def thetaSquareCusp : ℂ → ℂ :=
  fun q ↦ thetaThreeCusp q ^ 2

private theorem analyticAt_thetaSquareCusp : AnalyticAt ℂ thetaSquareCusp 0 :=
  analyticAt_cuspFunction_jacobiThetaThree_zero.pow 2
private theorem thetaThreeCusp_zero : thetaThreeCusp 0 = 1 := by
  have h := qExpansion_jacobiThetaThree_zero_coeff 0
  rw [UpperHalfPlane.qExpansion_coeff] at h
  norm_num [thetaThreeCusp] at h ⊢
  exact h

private theorem thetaSquareCusp_zero : thetaSquareCusp 0 = 1 := by
  simp [thetaSquareCusp, thetaThreeCusp_zero]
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
/-- `θ²` of the cusp function of `θ₃` is `θ₃⁽⁴⁾(0)/16`, by the iterated heat equation. -/
private theorem thetaThreeCusp_euler_sq {τ : ℂ} (hτ : 0 < τ.im) :
    Function.Periodic.qParam 2 τ *
        deriv (fun z ↦ z * deriv thetaThreeCusp z) (Function.Periodic.qParam 2 τ) =
      iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 / 16 := by
  have hj : (fun z ↦ jacobiThetaThree 0 z) = jacobiTheta := funext jacobiThetaThree_zero
  have h := Periodic.eulerDeriv_eulerDeriv_of_comp_qParam_eventuallyEq two_ne_zero
    (thetaThreeCusp_comp_qParam hτ)
  simp only [eulerDeriv_def, smul_eq_mul] at h
  rw [hj, deriv_deriv_jacobiTheta_eq_iteratedDeriv_four_jacobiThetaThree hτ.ne',
    two_div_two_pi_mul_I] at h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h]
  field_simp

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
/-- `θ² A = θ₃′′(0)² / 8 + θ₃ θ₃⁽⁴⁾(0) / 8`. -/
private theorem thetaSquareCusp_euler_sq {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    Function.Periodic.qParam 2 τ *
        deriv (fun z ↦ z * deriv thetaSquareCusp z) (Function.Periodic.qParam 2 τ) =
      iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 / 8 +
        jacobiThetaThree 0 τ * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 / 8 := by
  unfold thetaSquareCusp
  have hsq := eulerDeriv_eulerDeriv_fun_sq ha.contDiffAt
  simp only [eulerDeriv_def, smul_eq_mul] at hsq
  rw [hsq, thetaThreeCusp_euler hτ,
    thetaThreeCusp_euler_sq hτ, thetaThreeCusp_qParam hτ]
  ring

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
/-- `A θ² A = 2 (θ A)² + 4 X (1 - 16 X) A⁶`, from the relation for the fourth derivative of `θ₃`
at `0` and `λ (1 - λ) = (θ₂ θ₄ / θ₃²)⁴`. -/
private theorem thetaSquareCusp_differential_identity {τ : ℂ} (hτ : 0 < τ.im)
    (ha : AnalyticAt ℂ thetaThreeCusp (Function.Periodic.qParam 2 τ)) :
    thetaSquareCusp (Function.Periodic.qParam 2 τ) *
        (Function.Periodic.qParam 2 τ *
          deriv (fun z ↦ z * deriv thetaSquareCusp z) (Function.Periodic.qParam 2 τ)) =
      2 * (Function.Periodic.qParam 2 τ *
          deriv thetaSquareCusp (Function.Periodic.qParam 2 τ)) ^ 2 +
        4 * lambdaCusp (Function.Periodic.qParam 2 τ) *
          (1 - 16 * lambdaCusp (Function.Periodic.qParam 2 τ)) *
          thetaSquareCusp (Function.Periodic.qParam 2 τ) ^ 6 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have hprod : modularLambda τ * (1 - modularLambda τ) * jacobiThetaThree 0 τ ^ 10 =
      jacobiThetaThree 0 τ ^ 2 * jacobiThetaTwo 0 τ ^ 4 * jacobiThetaFour 0 τ ^ 4 := by
    rw [one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ,
      modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four hτ]
    field_simp
  rw [thetaSquareCusp_qParam hτ, lambdaCusp_qParam hτ, thetaSquareCusp_euler hτ ha,
    thetaSquareCusp_euler_sq hτ ha]
  linear_combination jacobiThetaThree 0 τ ^ 2 / 8 *
      jacobiThetaThree_mul_iteratedDeriv_four_sub_three_mul_sq_eq τ -
    jacobiThetaThree 0 τ ^ 2 / 4 * hprod

/-- Both differential equations hold on a punctured neighbourhood of `q = 0`: every such `q` is
`𝕢 2 τ` for some `τ` in the upper half-plane. -/
private theorem cuspDifferential_eventually :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      q * deriv lambdaCusp q = lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 2 ∧
        thetaSquareCusp q * (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
          2 * (q * deriv thetaSquareCusp q) ^ 2 +
            4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6 := by
  have hsmall : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 :=
    nhdsWithin_le_nhds ((continuous_norm.tendsto' 0 0 norm_zero).eventually (gt_mem_nhds one_pos))
  have han : ∀ᶠ q : ℂ in 𝓝[≠] 0, AnalyticAt ℂ thetaThreeCusp q :=
    nhdsWithin_le_nhds analyticAt_cuspFunction_jacobiThetaThree_zero.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, hsmall, han] with q hq hq1 hqa
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have hτ := Function.Periodic.im_invQParam_pos_of_norm_lt_one two_pos hq1 hq0
  have hright : Function.Periodic.qParam 2 (Function.Periodic.invQParam 2 q) = q :=
    Function.Periodic.qParam_right_inv two_ne_zero hq0
  simpa only [hright] using And.intro (lambdaCusp_euler hτ)
    (thetaSquareCusp_differential_identity hτ (by rw [hright]; exact hqa))
/-! ### Transport to Gauss's equation -/

/-- Gauss's hypergeometric operator with parameters `(1/2, 1/2; 1)` in the variable `16 x`,
multiplied by `16`. -/
private noncomputable def gaussHalfOperator (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  x * (1 - 16 * x) * deriv (deriv f) x + (1 - 32 * x) * deriv f x - 4 * f x
/-- `A ∘ X⁻¹`, the theta square in the variable `x = λ/16`. -/
private noncomputable def thetaSquareInLambda : ℂ → ℂ :=
  thetaSquareCusp ∘ lambdaCuspInverse

private theorem analyticAt_thetaSquareInLambda : AnalyticAt ℂ thetaSquareInLambda 0 := by
  have hout : AnalyticAt ℂ thetaSquareCusp (lambdaCuspInverse 0) := by
    rw [lambdaCuspInverse_zero]
    exact analyticAt_thetaSquareCusp
  exact hout.comp analyticAt_lambdaCuspInverse
private theorem thetaSquareInLambda_zero : thetaSquareInLambda 0 = 1 := by
  simp [thetaSquareInLambda, lambdaCuspInverse_zero, thetaSquareCusp_zero]

private theorem thetaSquareInLambda_comp_lambdaCusp :
    thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 0] thetaSquareCusp := by
  filter_upwards [lambdaCusp_inverse_comp] with q hq
  simp only [Function.comp_apply, id_eq] at hq
  simp only [thetaSquareInLambda, Function.comp_apply, hq]
private theorem deriv_lambdaCusp_gauss_factor {q : ℂ}
    (hX : AnalyticAt ℂ lambdaCusp q) (hA : AnalyticAt ℂ thetaSquareCusp q) :
    deriv (fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2) q =
      deriv lambdaCusp q * (1 - 32 * lambdaCusp q) * thetaSquareCusp q ^ 2 +
        2 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q *
          deriv thetaSquareCusp q := by
  have hXi := hX.differentiableAt.hasDerivAt
  convert ((hXi.fun_mul ((hXi.const_mul 16).const_sub 1)).fun_mul
    (hA.differentiableAt.hasDerivAt.fun_pow 2)).deriv using 1
  push_cast
  ring

/-- At a point `q` near `0` where both differential equations hold, and `X(q) ≠ 0`,
`1 - 16 X(q) ≠ 0`, `A(q) ≠ 0`, Gauss's operator annihilates `A ∘ X⁻¹` at `X(q)`. -/
private theorem gaussHalfOperator_eq_zero_of_cusp_data (q : ℂ)
    (hX : AnalyticAt ℂ lambdaCusp q) (hA : AnalyticAt ℂ thetaSquareCusp q)
    (hF : AnalyticAt ℂ thetaSquareInLambda (lambdaCusp q))
    (hcomp : thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp)
    (hXe : (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝 q]
      fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2)
    (hAe : thetaSquareCusp q * (q * deriv (fun z ↦ z * deriv thetaSquareCusp z) q) =
      2 * (q * deriv thetaSquareCusp q) ^ 2 +
        4 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 6)
    (hx0 : lambdaCusp q ≠ 0) (hx1 : 1 - 16 * lambdaCusp q ≠ 0)
    (ha0 : thetaSquareCusp q ≠ 0) :
    gaussHalfOperator thetaSquareInLambda (lambdaCusp q) = 0 := by
  -- `θ X` and `θ² X` from the first equation
  have hp : q * deriv lambdaCusp q =
      lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q ^ 2 := hXe.self_of_nhds
  have hXder := hXe.deriv_eq
  have hXd : deriv (fun z ↦ z * deriv lambdaCusp z) q =
      deriv lambdaCusp q + q * deriv (deriv lambdaCusp) q := by
    simpa only [eulerDeriv_def, smul_eq_mul] using
      deriv_eulerDeriv hX.deriv.differentiableAt
  rw [hXd, deriv_lambdaCusp_gauss_factor hX hA] at hXder
  have hr : q * deriv (fun z ↦ z * deriv lambdaCusp z) q =
      q * deriv lambdaCusp q * (1 - 32 * lambdaCusp q) * thetaSquareCusp q ^ 2 +
        2 * lambdaCusp q * (1 - 16 * lambdaCusp q) * thetaSquareCusp q *
          (q * deriv thetaSquareCusp q) := by
    rw [hXd]
    linear_combination q * hXder
  -- transport `θ A` and `θ² A` through `A = (A ∘ X⁻¹) ∘ X`
  have hvalue : thetaSquareInLambda (lambdaCusp q) = thetaSquareCusp q := hcomp.self_of_nhds
  have hcomp₂ := eulerDeriv_eulerDeriv_of_comp_eventuallyEq hX.contDiffAt hF.contDiffAt hcomp
  have hcomp₁ := eulerDeriv_of_comp_eventuallyEq hX.differentiableAt hF.differentiableAt hcomp
  simp only [eulerDeriv_def, smul_eq_mul] at hcomp₂ hcomp₁
  rw [hcomp₂, hr, hcomp₁, hp] at hAe
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx0 hx1) (pow_ne_zero 5 ha0))
  rw [mul_zero, gaussHalfOperator, hvalue]
  linear_combination hAe
private theorem eventually_analyticAt_thetaSquareInLambda_lambdaCusp :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ thetaSquareInLambda (lambdaCusp q) :=
  nhdsWithin_le_nhds
    (tendsto_lambdaCusp.eventually analyticAt_thetaSquareInLambda.eventually_analyticAt)

private theorem eventually_one_sub_lambdaCusp_ne_zero :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), 1 - 16 * lambdaCusp q ≠ 0 := by
  apply nhdsWithin_le_nhds
  have hc : ContinuousAt (fun q : ℂ ↦ 1 - 16 * lambdaCusp q) 0 :=
    continuousAt_const.sub
      (continuousAt_const.mul analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt)
  apply hc.eventually_ne
  rw [lambdaCusp_zero]
  norm_num
private theorem eventually_thetaSquareCusp_ne_zero :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), thetaSquareCusp q ≠ 0 :=
  nhdsWithin_le_nhds
    (analyticAt_thetaSquareCusp.continuousAt.eventually_ne (thetaSquareCusp_zero ▸ one_ne_zero))

/-- Gauss's operator annihilates `A ∘ X⁻¹` at `X(q)` for `q` in a punctured neighbourhood of
`0`. -/
private theorem gaussHalfOperator_thetaSquareInLambda_nhdsNE :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), gaussHalfOperator thetaSquareInLambda (lambdaCusp q) = 0 := by
  -- the first differential equation holds on a full neighbourhood of `0`, by continuity at `0`
  have hXeN : (fun z ↦ z * deriv lambdaCusp z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ lambdaCusp z * (1 - 16 * lambdaCusp z) * thetaSquareCusp z ^ 2 := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE (cuspDifferential_eventually.mono fun _ h ↦ h.1)
    simp [lambdaCusp_zero]
  -- collect the pointwise hypotheses of `gaussHalfOperator_eq_zero_of_cusp_data`
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hXeN.eventuallyEq_nhds,
    cuspDifferential_eventually.mono fun _ h ↦ h.2,
    nhdsWithin_le_nhds thetaSquareInLambda_comp_lambdaCusp.eventuallyEq_nhds,
    nhdsWithin_le_nhds lambdaCusp_inverse_comp.eventuallyEq_nhds,
    nhdsWithin_le_nhds analyticAt_cuspFunction_modularLambda_div_sixteen.eventually_analyticAt,
    nhdsWithin_le_nhds analyticAt_thetaSquareCusp.eventually_analyticAt,
    eventually_analyticAt_thetaSquareInLambda_lambdaCusp, eventually_one_sub_lambdaCusp_ne_zero,
    eventually_thetaSquareCusp_ne_zero] with q hq hXe hAe hcomp hleft hX hA hF hx1q ha0q
  -- `X(q) ≠ 0` for `q ≠ 0`, since `X⁻¹ ∘ X = id` near `0`
  have hx0 : lambdaCusp q ≠ 0 := fun hx ↦ by
    have h : lambdaCuspInverse (lambdaCusp q) = q := hleft.self_of_nhds
    rw [hx, lambdaCuspInverse_zero] at h
    exact Set.mem_compl_singleton_iff.mp hq h.symm
  exact gaussHalfOperator_eq_zero_of_cusp_data q hX hA hF hcomp hXe hAe hx0 hx1q ha0q
/-- Gauss's operator annihilates `A ∘ X⁻¹` on a neighbourhood of `0`. -/
private theorem gaussHalfOperator_thetaSquareInLambda_nhds :
    gaussHalfOperator thetaSquareInLambda =ᶠ[𝓝 (0 : ℂ)] 0 := by
  -- pull the punctured statement back along `X⁻¹`, which fixes `0` and is injective near `0`
  have hY : Tendsto lambdaCuspInverse (𝓝 0) (𝓝 0) := by
    simpa only [lambdaCuspInverse_zero] using analyticAt_lambdaCuspInverse.continuousAt.tendsto
  have hpull : ∀ᶠ x in 𝓝[≠] (0 : ℂ), lambdaCuspInverse x ≠ 0 →
      gaussHalfOperator thetaSquareInLambda (lambdaCusp (lambdaCuspInverse x)) = 0 :=
    nhdsWithin_le_nhds (hY.eventually
      (eventually_nhdsWithin_iff.mp gaussHalfOperator_thetaSquareInLambda_nhdsNE))
  have hodeNE : gaussHalfOperator thetaSquareInLambda =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    filter_upwards [self_mem_nhdsWithin, hpull, nhdsWithin_le_nhds lambdaCusp_comp_inverse]
      with x hx hp hr
    simp only [Function.comp_apply, id_eq] at hr
    have hy : lambdaCuspInverse x ≠ 0 := fun hy0 ↦ by
      rw [hy0, lambdaCusp_zero] at hr
      exact hx hr.symm
    simpa only [Pi.zero_apply, hr] using hp hy
  -- extend over the puncture: the operator applied to an analytic function is continuous at `0`
  have hGan : AnalyticAt ℂ (gaussHalfOperator thetaSquareInLambda) 0 := by
    unfold gaussHalfOperator
    exact (((analyticAt_id.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul
        analyticAt_thetaSquareInLambda.deriv.deriv).add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
        analyticAt_thetaSquareInLambda.deriv)).sub
      (analyticAt_const.mul analyticAt_thetaSquareInLambda)
  have hzero : gaussHalfOperator thetaSquareInLambda 0 = 0 :=
    tendsto_nhds_unique (hGan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hodeNE.symm)
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hodeNE hzero

/-- `A ∘ X⁻¹` in the variable `16 x` solves Gauss's equation with parameters `(1/2, 1/2; 1)` and
takes the value `1` at `0`, so it is `K₀`. -/
private theorem thetaSquareInLambda_eq_ellipticFirstKindK0 :
    thetaSquareInLambda =ᶠ[𝓝 (0 : ℂ)] ellipticFirstKindK0 := by
  have hw : AnalyticAt ℂ (fun z ↦ thetaSquareInLambda (16⁻¹ * z)) 0 :=
    (show AnalyticAt ℂ thetaSquareInLambda (16⁻¹ * 0) by
      simpa only [mul_zero] using analyticAt_thetaSquareInLambda).comp (by fun_prop)
  have hinv : Tendsto (fun z : ℂ ↦ 16⁻¹ * z) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id').tendsto' 0 0 (mul_zero _)
  have hode : ∀ᶠ z in 𝓝 (0 : ℂ),
      z * (1 - z) * deriv (deriv fun z ↦ thetaSquareInLambda (16⁻¹ * z)) z +
      (1 - (1 / 2 + 1 / 2 + 1) * z) * deriv (fun z ↦ thetaSquareInLambda (16⁻¹ * z)) z -
        1 / 2 * (1 / 2) * thetaSquareInLambda (16⁻¹ * z) = 0 := by
    filter_upwards [hinv.eventually gaussHalfOperator_thetaSquareInLambda_nhds] with z hz
    have h1 : deriv (fun z ↦ thetaSquareInLambda (16⁻¹ * z)) z =
        16⁻¹ * deriv thetaSquareInLambda (16⁻¹ * z) := by
      simpa only [smul_eq_mul] using deriv_comp_mul_left (16⁻¹ : ℂ) thetaSquareInLambda z
    have h2 : deriv (deriv fun z ↦ thetaSquareInLambda (16⁻¹ * z)) z =
        (16⁻¹ : ℂ) ^ 2 * deriv (deriv thetaSquareInLambda) (16⁻¹ * z) := by
      simpa only [smul_eq_mul] using
        TauCeti.deriv_deriv_comp_mul_left (16⁻¹ : ℂ) thetaSquareInLambda z
    simp only [gaussHalfOperator, Pi.zero_apply] at hz
    rw [h1, h2]
    linear_combination hz / 16
  have hG := hw.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation (a := 1 / 2) (b := 1 / 2)
    (fun k h ↦ Nat.cast_add_one_ne_zero k (by linear_combination h)) hode
  have hmul : Tendsto (fun x : ℂ ↦ 16 * x) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id').tendsto' 0 0 (mul_zero _)
  filter_upwards [hmul.eventually hG] with x hx
  simpa [thetaSquareInLambda_zero, ellipticFirstKindK0_apply] using hx
/-! ### The identities near the cusp -/

private theorem tendsto_qParam_two : Tendsto (Function.Periodic.qParam 2) (comap im atTop) (𝓝 0) :=
  (Function.Periodic.qParam_tendsto two_pos).mono_right nhdsWithin_le_nhds
private theorem eventually_im_pos : ∀ᶠ τ : ℂ in comap im atTop, 0 < τ.im :=
  tendsto_comap.eventually (eventually_gt_atTop 0)

/-- **The first-kind theta identity near the cusp**: `K₀(λ(τ)/16) = θ₃(0|τ)²` on a neighbourhood
of `i∞`. -/
theorem eventually_ellipticFirstKindK0_modularLambda_div_sixteen :
    ∀ᶠ τ : ℂ in comap im atTop,
      ellipticFirstKindK0 (modularLambda τ / 16) = jacobiThetaThree 0 τ ^ 2 := by
  filter_upwards [tendsto_qParam_two.eventually thetaSquareInLambda_comp_lambdaCusp,
    (tendsto_lambdaCusp.comp tendsto_qParam_two).eventually
      thetaSquareInLambda_eq_ellipticFirstKindK0, eventually_im_pos] with τ hcomp hK hτ
  simp only [Function.comp_apply, lambdaCusp_qParam hτ] at hcomp hK
  rw [← hK, hcomp, thetaSquareCusp_qParam hτ]
/-- At `q = 𝕢 2 τ` near `0`, the identity `A ∘ X⁻¹ = K₀` near `X(q)` gives
`K₀(X(q)) = A(q)` and `A′(q) = K₀′(X(q)) X′(q)`. -/
private theorem ellipticFirstKindK0_cusp_transport {q : ℂ}
    (hK : thetaSquareInLambda =ᶠ[𝓝 (lambdaCusp q)] ellipticFirstKindK0)
    (hcomp : thetaSquareInLambda ∘ lambdaCusp =ᶠ[𝓝 q] thetaSquareCusp)
    (hX : AnalyticAt ℂ lambdaCusp q) (hF : AnalyticAt ℂ thetaSquareInLambda (lambdaCusp q)) :
    ellipticFirstKindK0 (lambdaCusp q) = thetaSquareCusp q ∧
      deriv thetaSquareCusp q = deriv ellipticFirstKindK0 (lambdaCusp q) * deriv lambdaCusp q := by
  have h2 : thetaSquareInLambda (lambdaCusp q) = thetaSquareCusp q := hcomp.self_of_nhds
  refine ⟨hK.self_of_nhds.symm.trans h2, ?_⟩
  rw [← hcomp.deriv_eq, ← hK.deriv_eq,
    ← (hF.differentiableAt.hasDerivAt.comp q hX.differentiableAt.hasDerivAt).deriv]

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
  have hX := tendsto_lambdaCusp.comp tendsto_qParam_two
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℂ), ‖16 * x‖ < 1 :=
    ((continuous_const.mul continuous_id').norm.tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds one_pos)
  filter_upwards [hX.eventually thetaSquareInLambda_eq_ellipticFirstKindK0.eventuallyEq_nhds,
    tendsto_qParam_two.eventually thetaSquareInLambda_comp_lambdaCusp.eventuallyEq_nhds,
    hX.eventually hsmall,
    tendsto_qParam_two.eventually
      analyticAt_cuspFunction_jacobiThetaThree_zero.eventually_analyticAt,
    tendsto_qParam_two.eventually
      analyticAt_cuspFunction_modularLambda_div_sixteen.eventually_analyticAt,
    hX.eventually analyticAt_thetaSquareInLambda.eventually_analyticAt, eventually_im_pos]
    with τ hK hcomp hsmallτ hTanal hXanal hFanal hτ
  obtain ⟨hKval, hchain⟩ := ellipticFirstKindK0_cusp_transport hK hcomp hXanal hFanal
  exact ellipticSecondKindE0_eq_theta_of_cusp_data hτ hsmallτ hTanal hKval hchain

end TauCeti.ModularForm
