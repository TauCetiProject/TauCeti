/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EllipticSecondKindThetaIdentityCore

/-!
# Coefficient recurrence for the elliptic integral of the second kind

This file completes the exact low-order coefficient consequences of the core theta identity.
-/

public section

open Complex
open Topology
open scoped Manifold MatrixGroups Real UpperHalfPlane

namespace TauCeti.ModularForm

open Filter
open PowerSeries

private theorem analyticAt_cuspFunction_mul (a b : UpperHalfPlane → ℂ)
    (ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 a) 0)
    (hb : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 b) 0) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (a * b)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul ha.continuousAt hb.continuousAt]
  exact ha.mul hb

/-- Power-series form of the corrected identity; this is the recurrence used to determine every
coefficient of the continued second-kind function. -/
theorem qExpansion_ellipticSecondKindTheta_mul_thetaThree_sq :
    UpperHalfPlane.qExpansion 2
          (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z) *
        UpperHalfPlane.qExpansion 2
          (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z) ^ 2 =
      UpperHalfPlane.qExpansion 2
          (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z) ^ 4 +
        (1 / 3 : ℂ) • UpperHalfPlane.qExpansion 2 secondKindE2Polynomial := by
  let f : UpperHalfPlane → ℂ := fun z ↦ ellipticSecondKindTheta z
  let t3 : UpperHalfPlane → ℂ := fun z ↦ jacobiThetaThree 0 z
  let t4 : UpperHalfPlane → ℂ := fun z ↦ jacobiThetaFour 0 z
  let p : UpperHalfPlane → ℂ := secondKindE2Polynomial
  have hf : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
      periodic_comp_ofComplex_ellipticSecondKindTheta mdifferentiable_ellipticSecondKindTheta
      isBoundedAtImInfty_ellipticSecondKindTheta
  have ht3 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 t3) 0 :=
    analyticAt_cuspFunction_jacobiThetaThree
  have ht4 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 t4) 0 :=
    analyticAt_cuspFunction_jacobiThetaFour
  have hp : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 p) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
      periodic_comp_ofComplex_secondKindE2Polynomial mdifferentiable_secondKindE2Polynomial
      isBoundedAtImInfty_secondKindE2Polynomial
  have ht3sq := analyticAt_cuspFunction_mul t3 t3 ht3 ht3
  have ht4sq := analyticAt_cuspFunction_mul t4 t4 ht4 ht4
  have ht4four := analyticAt_cuspFunction_mul (t4 * t4) (t4 * t4) ht4sq ht4sq
  have hpdiv : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 ((1 / 3 : ℂ) • p)) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hp.continuousAt]
    exact hp.const_smul
  have heq : f * (t3 * t3) = (t4 * t4) * (t4 * t4) + (1 / 3 : ℂ) • p := by
    funext z
    change ellipticSecondKindTheta z *
        (jacobiThetaThree 0 z * jacobiThetaThree 0 z) =
      (jacobiThetaFour 0 z * jacobiThetaFour 0 z) *
          (jacobiThetaFour 0 z * jacobiThetaFour 0 z) +
        (1 / 3 : ℂ) * secondKindE2Polynomial z
    rw [ellipticSecondKindTheta_eq_E2_polynomial z.im_pos,
      secondKindE2Polynomial_apply]
    field_simp [jacobiThetaThree_zero_ne_zero z.im_pos]
  change UpperHalfPlane.qExpansion 2 f * UpperHalfPlane.qExpansion 2 t3 ^ 2 =
    UpperHalfPlane.qExpansion 2 t4 ^ 4 +
      (1 / 3 : ℂ) • UpperHalfPlane.qExpansion 2 p
  rw [pow_two, ← UpperHalfPlane.qExpansion_mul ht3 ht3,
    ← UpperHalfPlane.qExpansion_mul hf ht3sq, heq,
    UpperHalfPlane.qExpansion_add ht4four hpdiv,
    UpperHalfPlane.qExpansion_mul ht4sq ht4sq,
    UpperHalfPlane.qExpansion_mul ht4 ht4,
    UpperHalfPlane.qExpansion_smul hp]
  ring

private theorem powerSeries_coeff_mul_zero (A B : PowerSeries ℂ) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
  simp [PowerSeries.coeff_mul]

private theorem powerSeries_coeff_mul_two (A B : PowerSeries ℂ) :
    (A * B).coeff 2 =
      A.coeff 0 * B.coeff 2 + A.coeff 1 * B.coeff 1 + A.coeff 2 * B.coeff 0 := by
  rw [PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]
  ring

private theorem powerSeries_coeff_mul_three (A B : PowerSeries ℂ) :
    (A * B).coeff 3 = A.coeff 0 * B.coeff 3 + A.coeff 1 * B.coeff 2 +
      A.coeff 2 * B.coeff 1 + A.coeff 3 * B.coeff 0 := by
  rw [PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]
  ring

/-- The corrected continuation starts `1 - 4q + 20q² - 64q³` in the period-two parameter
`q = exp (π i τ)`. -/
theorem qExpansion_ellipticSecondKindTheta_coeff_zero_one_two_three :
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 0 = 1 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 1 = -4 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 2 = 20 ∧
    (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 3 = -64 := by
  let F := UpperHalfPlane.qExpansion 2
    (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)
  let T3 := UpperHalfPlane.qExpansion 2
    (fun z : UpperHalfPlane ↦ jacobiThetaThree 0 z)
  let T4 := UpperHalfPlane.qExpansion 2
    (fun z : UpperHalfPlane ↦ jacobiThetaFour 0 z)
  let P := UpperHalfPlane.qExpansion 2 secondKindE2Polynomial
  have H : F * T3 ^ 2 = T4 ^ 4 + (1 / 3 : ℂ) • P := by
    exact qExpansion_ellipticSecondKindTheta_mul_thetaThree_sq
  have hF0 : F.coeff 0 = 1 := qExpansion_ellipticSecondKindTheta_coeff_zero
  rcases qExpansion_jacobiThetaThree_coeff_zero_one_two_three with
    ⟨hT30, hT31, hT32, hT33⟩
  rcases qExpansion_jacobiThetaFour_coeff_zero_one_two_three with
    ⟨hT40, hT41, hT42, hT43⟩
  rcases secondKindE2QCoeff_zero_one_two_three with ⟨_, hP1, hP2, hP3⟩
  have hPc (n : ℕ) : P.coeff n = secondKindE2QCoeff n :=
    qExpansion_secondKindE2Polynomial_coeff n
  have H1 := congrArg (PowerSeries.coeff 1) H
  have H2 := congrArg (PowerSeries.coeff 2) H
  have H3 := congrArg (PowerSeries.coeff 3) H
  dsimp only [F, T3, T4, P] at hF0 hT30 hT31 hT32 hT33 hT40 hT41 hT42 hT43
  dsimp only [F, T3, T4, P] at H1 H2 H3 hPc
  simp only [pow_succ, pow_zero, one_mul] at H1 H2 H3
  simp only [map_add, map_smul] at H1 H2 H3
  simp only [PowerSeries.coeff_one_mul, powerSeries_coeff_mul_zero,
    powerSeries_coeff_mul_two, powerSeries_coeff_mul_three] at H1 H2 H3
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at H1 H2 H3
  simp only [powerSeries_coeff_mul_zero] at H1 H2 H3
  simp only [hF0, hT30, hT31, mul_one, one_div, hT40, hT41, mul_neg,
    hPc, hP1, smul_eq_mul, hT32, mul_zero, zero_add, add_zero, hT42, neg_mul,
    neg_neg, hP2, hT33, zero_mul, hT43, neg_zero, hP3] at H1 H2 H3
  have hF1 : (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 1 = -4 := by
    linear_combination H1
  rw [hF1] at H2 H3
  have hF2 : (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 2 = 20 := by
    linear_combination H2
  rw [hF2] at H3
  have hF3 : (UpperHalfPlane.qExpansion 2
      (fun z : UpperHalfPlane ↦ ellipticSecondKindTheta z)).coeff 3 = -64 := by
    linear_combination H3
  constructor
  · exact hF0
  constructor
  · exact hF1
  exact ⟨hF2, hF3⟩

/-- The defining theta expression has a nonzero denominator throughout the upper half-plane. -/
theorem ellipticSecondKindTheta_denominator_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree 0 τ ^ 3 ≠ 0 :=
  pow_ne_zero 3 (jacobiThetaThree_zero_ne_zero hτ)

end TauCeti.ModularForm
