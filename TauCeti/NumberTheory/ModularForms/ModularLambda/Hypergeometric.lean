/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Coordinate
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne

/-!
# Jacobi's hypergeometric identity in the integral variable `x = λ / 16`

Let `K₀(x) = ∑ₙ C(2n, n)² xⁿ` (`TauCeti.centralBinomSqSeries`). This is Gauss's function
`₂F₁(1/2, 1/2; 1; 16 x)` (`TauCeti.taylorSeries_ordinaryHypergeometric_sixteen_mul`). Jacobi's
formula `K(k) = (π/2) θ₃²` for the complete elliptic integral, read through
`K(k) = (π/2) ₂F₁(1/2, 1/2; 1; k²)` and `k² = λ`, says `₂F₁(1/2, 1/2; 1; λ(τ)) = θ₃(τ)²` on the
imaginary axis. In the nome `q = exp (π i τ)` both sides are holomorphic near `q = 0`, so by the
identity theorem they agree there, and comparing Taylor coefficients gives an identity of integral
power series. With `x(q) = λ / 16 = q - 8 q² + ⋯`
(`TauCeti.ModularForm.modularLambdaCoordinate`),

  `K₀(x(q)) = θ₃(q)² = (∑_{n ∈ ℤ} q^{n²})²` in `ℤ⟦q⟧`.

The identity is local at the cusp `∞`: `λ` is invariant under `Γ(2)`, while `θ₃²` is a form of
weight one on `Γ(2)` with the character `χ₄(d)` (`TauCeti.jacobiTheta_smul_sq_of_mem_Gamma_two`).

## Main results

* `TauCeti.ModularForm.centralBinomSqSeries_subst_modularLambdaCoordinate`: Jacobi's identity
  `K₀(x(q)) = θ₃(q)²` as integral power series.
* `TauCeti.ModularForm.eventually_hasSum_centralBinom_sq_mul_modularLambda_div_sixteen_pow`: the
  same identity of functions, `∑ₙ C(2n, n)² (λ(τ) / 16)ⁿ = θ₃(τ)²` for `im τ` large.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), (1.1.4)–(1.1.5), p. 631, and Remark 7.2.3, p. 688.
* NIST *Digital Library of Mathematical Functions*, 19.5.1 and 20.9.2.
-/

public noncomputable section

open Complex Filter PowerSeries UpperHalfPlane
open scoped Topology

namespace TauCeti

namespace ModularForm

/-- The function `y ↦ ₂F₁(1/2, 1/2; 1; 16 y)` is analytic at `y = 0`. -/
private theorem analyticAt_ordinaryHypergeometric_sixteen_mul :
    AnalyticAt ℂ (fun y : ℂ ↦ ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * y)) 0 :=
  (analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1 (16 * 0)
    (by simp)).comp (analyticAt_const.mul analyticAt_id)

/-- **Jacobi's identity near `q = 0`**: in the nome `q = exp (π i τ)`,
`₂F₁(1/2, 1/2; 1; 16 x(q)) = θ₃(q)²` on a neighbourhood of `q = 0`, where `x(q)` is the cusp
function of `λ / 16`. -/
private theorem eventuallyEq_ordinaryHypergeometric_cuspFunction :
    (fun q ↦ ₂F₁ (1 / 2 : ℂ) (1 / 2) 1
        (16 * cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) q)) =ᶠ[𝓝 0]
      fun q ↦ cuspFunction 2 (fun τ : ℍ ↦ jacobiTheta τ) q ^ 2 := by
  refine ((analyticAt_ordinaryHypergeometric_sixteen_mul.comp_of_eq
    analyticAt_cuspFunction_modularLambda_div_sixteen
    cuspFunction_modularLambda_div_sixteen_zero).frequently_eq_iff_eventually_eq
      (analyticAt_cuspFunction_two_jacobiTheta.pow 2)).mp ?_
  refine ((Function.Periodic.qParam_tendsto two_pos).comp
    tendsto_I_mul_comap_im_atTop).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := ordinaryHypergeometric_thetaModulus_sq ht
  rw [← modularLambda_eq_thetaModulus_sq (by simpa using ht), jacobiThetaThree_zero] at h
  have hτ := cuspFunction_modularLambda_div_sixteen_qParam ⟨I * t, by simpa using ht⟩
  have hθ := cuspFunction_two_jacobiTheta_qParam ⟨I * t, by simpa using ht⟩
  simpa only [Function.comp_apply, Pi.pow_apply, hτ, hθ,
    mul_div_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] using h

/-- **Jacobi's hypergeometric identity**, as an identity of integral power series: substituting
the integral formal coordinate `x = λ / 16 = q - 8 q² + ⋯` into `K₀ = ∑ₙ C(2n, n)² Xⁿ` gives the
square of `θ₃ = 1 + 2 ∑_{n ≥ 1} q^{n²}`. Here `q = exp (π i τ)`. -/
theorem centralBinomSqSeries_subst_modularLambdaCoordinate :
    (centralBinomSqSeries ℤ).subst modularLambdaCoordinate.toPowerSeries =
      (mk fun m ↦ if m = 0 then 1 else if IsSquare m then 2 else 0 : ℤ⟦X⟧) ^ 2 := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  have hx := analyticAt_cuspFunction_modularLambda_div_sixteen
  have hθ := analyticAt_cuspFunction_two_jacobiTheta
  have hcomp := taylorSeries_comp (a := 0)
    (cuspFunction_modularLambda_div_sixteen_zero ▸ analyticAt_ordinaryHypergeometric_sixteen_mul) hx
  rw [cuspFunction_modularLambda_div_sixteen_zero, map_zero, sub_zero,
    taylorSeries_ordinaryHypergeometric_sixteen_mul] at hcomp
  -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, the form in which
  -- Mathlib states `PowerSeries.map_subst`, so it is applied as a term rather than rewritten
  have hmap : PowerSeries.map (Int.castRingHom ℂ)
      ((centralBinomSqSeries ℤ).subst modularLambdaCoordinate.toPowerSeries) =
        ((centralBinomSqSeries ℤ).map (Int.castRingHom ℂ)).subst
          (modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ)) :=
    PowerSeries.map_subst modularLambdaCoordinate.hasSubst _
  rw [hmap, map_centralBinomSqSeries,
    modularLambdaCoordinate_map_eq_qExpansion, UpperHalfPlane.qExpansion_eq_taylorSeries hx,
    ← hcomp, map_pow, ← qExpansion_two_jacobiTheta, UpperHalfPlane.qExpansion_eq_taylorSeries hθ,
    ← taylorSeries_pow hθ]
  exact taylorSeries_congr eventuallyEq_ordinaryHypergeometric_cuspFunction

/-- **Jacobi's hypergeometric identity** near the cusp `i∞`: for `τ` with large imaginary part,
`∑ₙ C(2n, n)² (λ(τ) / 16)ⁿ` converges to `θ₃(τ)²`. -/
theorem eventually_hasSum_centralBinom_sq_mul_modularLambda_div_sixteen_pow :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n ↦ (n.centralBinom : ℂ) ^ 2 * (modularLambda τ / 16) ^ n)
        (jacobiTheta τ ^ 2) := by
  have hq := qParam_tendsto_atImInfty two_pos
  have hsmall : ∀ᶠ q in 𝓝 0, ‖16 * cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) q‖ < 1 := by
    have h := (continuousAt_const.mul
      analyticAt_cuspFunction_modularLambda_div_sixteen.continuousAt).tendsto (x := (0 : ℂ))
      (f := fun q ↦ (16 : ℂ) * cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) q)
    rw [cuspFunction_modularLambda_div_sixteen_zero, mul_zero] at h
    simpa using h.eventually (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hq.eventually eventuallyEq_ordinaryHypergeometric_cuspFunction,
    hq.eventually hsmall] with τ hτ hτ'
  simp only [cuspFunction_modularLambda_div_sixteen_qParam, cuspFunction_two_jacobiTheta_qParam,
    mul_div_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] at hτ hτ'
  rw [← hτ]
  convert hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 hτ' using 2 with n
  rw [← coeff_centralBinomSqSeries, centralBinomSqSeries_eq_rescale, coeff_rescale, coeff_mk,
    smul_eq_mul, mul_comm (16 ^ n), mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]

end ModularForm

end TauCeti
