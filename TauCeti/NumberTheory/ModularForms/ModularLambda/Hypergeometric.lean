/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Coordinate
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne
import TauCeti.RingTheory.Binomial

/-!
# Jacobi's hypergeometric identity in the integral variable `x = λ / 16`

Let `K₀(x) = ∑ₙ C(2n, n)² xⁿ`. Since `(1/2)ₙ / n! = C(2n, n) / 4ⁿ`, this is Gauss's function
`₂F₁(1/2, 1/2; 1; 16 x)`, and it solves the hypergeometric equation
`x (1 - 16 x) y'' + (1 - 32 x) y' - 4 y = 0`. Jacobi's formula `K(k) = (π/2) θ₃²` for the complete
elliptic integral, read through `K(k) = (π/2) ₂F₁(1/2, 1/2; 1; k²)` and `k² = λ`, says
`₂F₁(1/2, 1/2; 1; λ(τ)) = θ₃(τ)²` on the imaginary axis. In the nome `q = exp (π i τ)` both sides
are holomorphic near `q = 0`, so by the identity theorem they agree there, and comparing Taylor
coefficients gives an identity of integral power series. With `x(q) = λ / 16 = q - 8 q² + ⋯`
(`TauCeti.ModularForm.modularLambdaCoordinate`),

  `K₀(x(q)) = θ₃(q)² = (∑_{n ∈ ℤ} q^{n²})²` in `ℤ⟦q⟧`.

The identity is local at the cusp `∞`: `λ` is invariant under `Γ(2)`, while `θ₃²` is a form of
weight one on `Γ(2)` with the character `χ₋₄(d)` (`TauCeti.jacobiTheta_smul_sq_of_mem_Gamma_two`).

## Main results

* `TauCeti.centralBinomSqSeries`: the integral series `K₀ = ∑ₙ C(2n, n)² Xⁿ`, and
  `TauCeti.centralBinomSqSeries_hypergeometricEquation`: its hypergeometric equation.
* `TauCeti.taylorSeries_ordinaryHypergeometric_sixteen_mul`: `K₀` is the Taylor series at `0` of
  `y ↦ ₂F₁(1/2, 1/2; 1; 16 y)`.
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

section Semiring

variable (R : Type*) [Semiring R]

/-- The integral power series `K₀ = ∑ₙ C(2n, n)² Xⁿ`. Over `ℂ` it is the Taylor series at `0` of
`₂F₁(1/2, 1/2; 1; 16 X)` (`TauCeti.taylorSeries_ordinaryHypergeometric_sixteen_mul`). -/
def centralBinomSqSeries : R⟦X⟧ :=
  mk fun n ↦ (n.centralBinom : R) ^ 2

variable {R}

@[simp]
theorem coeff_centralBinomSqSeries (n : ℕ) :
    coeff n (centralBinomSqSeries R) = (n.centralBinom : R) ^ 2 :=
  coeff_mk _ _

@[simp]
theorem map_centralBinomSqSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (centralBinomSqSeries R).map f = centralBinomSqSeries S := by
  ext n
  simp

end Semiring

/-- **The hypergeometric equation of `K₀`**: `X (1 - 16 X) K₀'' + (1 - 32 X) K₀' - 4 K₀ = 0`.
Coefficientwise this is the recurrence `(n + 1)² C(2n + 2, n + 1)² = 4 (2n + 1)² C(2n, n)²`. -/
theorem centralBinomSqSeries_hypergeometricEquation {R : Type*} [CommRing R] :
    X * (1 - 16 * X) * d⁄dX (d⁄dX (centralBinomSqSeries R)) +
      (1 - 32 * X) * d⁄dX (centralBinomSqSeries R) - 4 * centralBinomSqSeries R = 0 := by
  set K := centralBinomSqSeries R
  have hrec (n : ℕ) : ((n : R) + 1) * ((n + 1).centralBinom : R) =
      2 * (2 * n + 1) * (n.centralBinom : R) := by
    simpa using congrArg (Nat.cast (R := R)) (Nat.succ_mul_centralBinom_succ n)
  -- Split off the constant factors, so that every coefficient is a shifted coefficient of `K`.
  have hsplit : X * (1 - 16 * X) * d⁄dX (d⁄dX K) + (1 - 32 * X) * d⁄dX K - 4 * K =
      X * d⁄dX (d⁄dX K) - C (16 : R) * (X * (X * d⁄dX (d⁄dX K))) + d⁄dX K -
        C (32 : R) * (X * d⁄dX K) - C (4 : R) * K := by
    simp only [map_ofNat]
    ring
  rw [hsplit]
  ext n
  rcases n with _ | _ | n
  · simp only [map_add, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative,
      coeff_centralBinomSqSeries, K, map_zero]
    linear_combination (((0 + 1).centralBinom : R) + 2 * (Nat.centralBinom 0 : R)) * hrec 0
  · simp only [map_add, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_succ_X_mul, coeff_derivative,
      coeff_centralBinomSqSeries, K, map_zero]
    push_cast
    linear_combination (2 * ((1 + 1).centralBinom : R) + 6 * (Nat.centralBinom 1 : R)) * hrec 1
  · simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
      coeff_centralBinomSqSeries, K, map_zero]
    push_cast
    have h := hrec (n + 1 + 1)
    push_cast at h
    linear_combination (((n : R) + 3) * ((n + 1 + 1 + 1).centralBinom : R) +
      2 * (2 * ((n : R) + 2) + 1) * ((n + 1 + 1).centralBinom : R)) * h

private theorem sixteen_pow_eq_four_pow_sq (n : ℕ) : (16 : ℂ) ^ n = (4 ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **`K₀` is Gauss's function at `16 X`**: the Taylor series at `0` of
`y ↦ ₂F₁(1/2, 1/2; 1; 16 y)` is `K₀`, because `(1/2)ₙ / n! = C(2n, n) / 4ⁿ`. -/
theorem taylorSeries_ordinaryHypergeometric_sixteen_mul :
    taylorSeries (fun y : ℂ ↦ ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * y)) 0 = centralBinomSqSeries ℂ := by
  have hF : HasFPowerSeriesAt (₂F₁ (1 / 2 : ℂ) (1 / 2) 1 : ℂ → ℂ)
      (ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2) 1) 0 :=
    ((ordinaryHypergeometricSeries ℂ (1 / 2 : ℂ) (1 / 2) 1).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le (one_le_radius_ordinaryHypergeometricSeries ℂ _ _ _))).hasFPowerSeriesAt
  rw [taylorSeries_comp_mul_left_zero hF.analyticAt]
  ext n
  rw [coeff_rescale, hF.coeff_taylorSeries, ordinaryHypergeometricSeries,
    FormalMultilinearSeries.coeff_ofScalars,
    ordinaryHypergeometricCoefficient_one_eq_multichoose_mul, one_div, Ring.multichoose_inv_two,
    coeff_centralBinomSqSeries, sixteen_pow_eq_four_pow_sq]
  field_simp

namespace ModularForm

/-- The width-two cusp function of `λ / 16` evaluated at `q = exp (π i τ)` is `λ(τ) / 16`. -/
private theorem cuspFunction_modularLambda_div_sixteen_qParam (τ : ℍ) :
    cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) (Function.Periodic.qParam 2 τ) =
      modularLambda τ / 16 :=
  eq_cuspFunction τ two_ne_zero (periodic_comp_ofComplex fun τ ↦ by
    simp only [coe_vadd, ofReal_ofNat]
    rw [add_comm, modularLambda_add_two])

/-- The width-two cusp function of `θ₃` evaluated at `q = exp (π i τ)` is `θ₃(τ)`. -/
private theorem cuspFunction_jacobiTheta_qParam (τ : ℍ) :
    cuspFunction 2 (fun τ : ℍ ↦ jacobiTheta τ) (Function.Periodic.qParam 2 τ) = jacobiTheta τ :=
  eq_cuspFunction τ two_ne_zero (periodic_comp_ofComplex fun τ ↦ by
    simp only [coe_vadd, ofReal_ofNat]
    rw [add_comm, periodic_jacobiTheta])

/-- The cusp function `x(q)` of `λ / 16` vanishes at `q = 0`. -/
private theorem cuspFunction_modularLambda_div_sixteen_zero :
    cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) 0 = 0 := by
  rw [← constantCoeff_taylorSeries (a := 0)
      (f := cuspFunction 2 fun τ : ℍ ↦ modularLambda τ / 16),
    ← UpperHalfPlane.qExpansion_eq_taylorSeries analyticAt_cuspFunction_modularLambda_div_sixteen,
    ← modularLambdaCoordinate_map_eq_qExpansion, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, FormalCoordinate.constantCoeff_toPowerSeries, map_zero]

/-- The function `y ↦ ₂F₁(1/2, 1/2; 1; 16 y)` is analytic at `y = 0`. -/
private theorem analyticAt_ordinaryHypergeometric_sixteen_mul :
    AnalyticAt ℂ (fun y : ℂ ↦ ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 (16 * y)) 0 :=
  (analyticOnNhd_ordinaryHypergeometric ℂ (1 / 2 : ℂ) (1 / 2) 1 (16 * 0)
    (by simp)).comp (analyticAt_const.mul analyticAt_id)

/-- **Jacobi's identity near `q = 0`**: in the nome `q = exp (π i τ)`,
`₂F₁(1/2, 1/2; 1; 16 x(q)) = θ₃(q)²` on a neighbourhood of `q = 0`, where `x(q)` is the cusp
function of `λ / 16`. Both sides are analytic at `0` and agree at `q = exp (-π t)`, `t > 0`, by
Jacobi's formula on the imaginary axis. -/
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
  have hθ := cuspFunction_jacobiTheta_qParam ⟨I * t, by simpa using ht⟩
  simpa only [Function.comp_apply, Pi.pow_apply, hτ, hθ,
    mul_div_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] using h

/-- The `q`-expansion of `θ₃` in `q = exp (π i τ)` is `1 + 2 ∑_{n ≥ 1} q^{n²}`, with integer
coefficients. -/
private theorem qExpansion_two_jacobiTheta :
    qExpansion 2 (fun τ : ℍ ↦ jacobiTheta τ) =
      (mk fun m ↦ if m = 0 then 1 else if IsSquare m then 2 else 0 : ℤ⟦X⟧).map
        (Int.castRingHom ℂ) := by
  ext m
  rw [show (fun τ : ℍ ↦ jacobiTheta τ) = ZLattice.thetaSeries (Submodule.span ℤ {(1 : ℝ)}) from
      funext fun τ ↦ (ZLattice.thetaSeries_span_one τ).symm,
    ZLattice.qExpansion_two_thetaSeries_span_one_coeff, coeff_map, coeff_mk]
  split_ifs <;> simp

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
  simp only [cuspFunction_modularLambda_div_sixteen_qParam, cuspFunction_jacobiTheta_qParam,
    mul_div_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] at hτ hτ'
  rw [← hτ]
  convert hasSum_multichoose_sq_mul_pow (1 / 2 : ℂ) hτ' using 2 with n
  rw [one_div, Ring.multichoose_inv_two, div_pow, div_pow, sixteen_pow_eq_four_pow_sq]
  ring

end ModularForm

end TauCeti
