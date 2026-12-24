/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EllipticIntegral.SecondKind.Theta
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The `q`-expansion of the second-kind theta expression

Let `F = (θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³` be the theta expression
`TauCeti.ModularForm.ellipticSecondKindTheta` and `P(τ) = 5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ)`. Since
`F θ₃² = θ₄⁴ + P / 3` on the upper half-plane, the period-two `q`-expansions satisfy the same
identity of power series. The coefficients of `θ₃`, `θ₄` and `P` are explicit
(`TauCeti.qExpansion_jacobiThetaThree_zero_coeff`, `TauCeti.qExpansion_jacobiThetaFour_zero_coeff`,
`TauCeti.ModularForm.qExpansion_secondKindE2Combination_coeff`) and the constant coefficient of
`θ₃²` is `1`, so the identity determines every coefficient of `F` recursively. The first four are
`1, -4, 20, -64`, in agreement with Calegari–Dimitrov–Tang (§7.4.2).

## Main results

* `TauCeti.ModularForm.qExpansion_ellipticSecondKindTheta_mul_qExpansion_jacobiThetaThree_zero_sq`:
  the power-series identity `F θ₃² = θ₄⁴ + P / 3`.
* `TauCeti.ModularForm.qExpansion_ellipticSecondKindTheta_coeff_zero_one_two_three`:
  `F = 1 - 4 q + 20 q² - 64 q³ + O(q⁴)`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), no. 3, 627–702, §7.4.2 (arXiv:2109.09040v4, §7.4.2).
-/

public section

open Complex PowerSeries
open scoped UpperHalfPlane

namespace TauCeti.ModularForm

/-- **The power-series identity** `F θ₃² = θ₄⁴ + P / 3` between the period-two `q`-expansions of
the theta expression `F`, of `θ₃(0|·)`, of `θ₄(0|·)` and of `P`. -/
theorem qExpansion_ellipticSecondKindTheta_mul_qExpansion_jacobiThetaThree_zero_sq :
    UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z) *
        UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z) ^ 2 =
      UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z) ^ 4 +
        (1 / 3 : ℂ) • UpperHalfPlane.qExpansion 2 secondKindE2Combination := by
  have hF := analyticAt_cuspFunction_ellipticSecondKindTheta
  have h3 := analyticAt_cuspFunction_jacobiThetaThree_zero
  have h4 := analyticAt_cuspFunction_jacobiThetaFour_zero
  have hP := analyticAt_cuspFunction_secondKindE2Combination
  have h3pow : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 ((fun z : ℍ ↦ jacobiThetaThree 0 z) ^ 2)) 0 := by
    rw [UpperHalfPlane.cuspFunction_pow h3.continuousAt]
    exact h3.pow 2
  have h4pow : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 ((fun z : ℍ ↦ jacobiThetaFour 0 z) ^ 4)) 0 := by
    rw [UpperHalfPlane.cuspFunction_pow h4.continuousAt]
    exact h4.pow 4
  have hP3 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 ((1 / 3 : ℂ) • secondKindE2Combination))
      0 := by
    rw [UpperHalfPlane.cuspFunction_smul hP.continuousAt]
    exact hP.const_smul
  -- the identity of functions on the upper half-plane
  have heq : (fun z : ℍ ↦ ellipticSecondKindTheta z) *
      (fun z : ℍ ↦ jacobiThetaThree 0 z) ^ 2 =
      (fun z : ℍ ↦ jacobiThetaFour 0 z) ^ 4 +
        (1 / 3 : ℂ) • secondKindE2Combination := by
    funext z
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    rw [ellipticSecondKindTheta_eq_jacobiThetaFour_pow_add_secondKindE2Combination_div]
    field_simp [jacobiThetaThree_zero_ne_zero z.im_pos]
  rw [← UpperHalfPlane.qExpansion_pow h3 2, ← UpperHalfPlane.qExpansion_mul hF h3pow, heq,
    UpperHalfPlane.qExpansion_add h4pow hP3, UpperHalfPlane.qExpansion_pow h4 4,
    UpperHalfPlane.qExpansion_smul hP]

/-- The first coefficients of `θ₃(0|·)`: `1, 2, 0, 0`. -/
private theorem qExpansion_jacobiThetaThree_zero_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)).coeff 1 = 2 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)).coeff 2 = 0 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaThree 0 z)).coeff 3 = 0 := by
  have h2 : ¬IsSquare 2 := Nat.prime_two.prime.not_isSquare
  have h3 : ¬IsSquare 3 := Nat.prime_three.prime.not_isSquare
  norm_num [qExpansion_jacobiThetaThree_zero_coeff, h2, h3]

/-- The first coefficients of `θ₄(0|·)`: `1, -2, 0, 0`. -/
private theorem qExpansion_jacobiThetaFour_zero_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)).coeff 1 = -2 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)).coeff 2 = 0 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ jacobiThetaFour 0 z)).coeff 3 = 0 := by
  have h2 : ¬IsSquare 2 := Nat.prime_two.prime.not_isSquare
  have h3 : ¬IsSquare 3 := Nat.prime_three.prime.not_isSquare
  norm_num [qExpansion_jacobiThetaFour_zero_coeff, h2, h3]

/-- **The first coefficients of the theta expression**: in `q = e^{π i τ}`,
`(θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³ = 1 - 4 q + 20 q² - 64 q³ + O(q⁴)`. -/
theorem qExpansion_ellipticSecondKindTheta_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 1 = -4 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 2 = 20 ∧
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 3 = -64 := by
  have hF0 := qExpansion_ellipticSecondKindTheta_coeff_zero
  obtain ⟨hT30, hT31, hT32, hT33⟩ := qExpansion_jacobiThetaThree_zero_coeff_zero_one_two_three
  obtain ⟨hT40, hT41, hT42, hT43⟩ := qExpansion_jacobiThetaFour_zero_coeff_zero_one_two_three
  obtain ⟨-, hP1, hP2, hP3⟩ := secondKindE2CombinationCoeff_zero_one_two_three
  -- read off the coefficients of `X`, `X²` and `X³` in `F θ₃² = θ₄⁴ + P / 3`
  have H := qExpansion_ellipticSecondKindTheta_mul_qExpansion_jacobiThetaThree_zero_sq
  have H1 := congrArg (PowerSeries.coeff 1) H
  have H2 := congrArg (PowerSeries.coeff 2) H
  have H3 := congrArg (PowerSeries.coeff 3) H
  simp only [pow_succ, pow_zero, one_mul, map_add, map_smul, PowerSeries.coeff_one_mul,
    PowerSeries.coeff_two_mul, PowerSeries.coeff_three_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    qExpansion_secondKindE2Combination_coeff] at H1 H2 H3
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, hT30, hT31, hT32, hT33,
    hT40, hT41, hT42, hT43, hP1, hP2, hP3,
    smul_eq_mul] at H1 H2 H3
  -- solve the triangular system for the coefficients one at a time
  have hF1 :
      (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 1 = -4 := by
    linear_combination H1
  rw [hF1] at H2 H3
  have hF2 :
      (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 2 = 20 := by
    linear_combination H2
  rw [hF2] at H3
  exact ⟨hF0, hF1, hF2, by linear_combination H3⟩

end TauCeti.ModularForm
