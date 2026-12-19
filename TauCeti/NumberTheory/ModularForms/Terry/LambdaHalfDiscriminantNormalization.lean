/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.QExpansion
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.RepresentationTheory.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Order
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# Weight normalization by the half-scaled discriminant

This file constructs the scalar factor used to turn an even-weight vector-valued component into
weight zero over the level-two group.  The arithmetic choice of an auxiliary product of `E₄`,
`E₆`, and `Δ` is explicit in every residue class; in particular weight `2` uses `E₄ E₆` of
weight `10`.

The analytic unit is normalized with `Δ(τ / 2)`, not `Δ(τ)`.  This makes both numerator and
denominator start in degree one for the nome `q = exp (π i τ)`.
-/

public noncomputable section

open Complex UpperHalfPlane Topology PowerSeries
open EisensteinSeries
open scoped MatrixGroups Manifold

namespace TauCeti.ModularForm

/-! ## The analytic unit and its integral formal series -/

/-- The half-scaled argument in the upper half-plane. -/
def halfArgument (tau : ℍ) : ℍ :=
  ⟨(tau : ℂ) / 2, by simpa using tau.im_pos⟩

@[simp]
theorem coe_halfArgument (tau : ℍ) : (halfArgument tau : ℂ) = (tau : ℂ) / 2 :=
  by simp [halfArgument]

/-- The normalized ratio `lambda(tau) / (16 Delta(tau / 2))`.  The half-scaled
discriminant is essential: both its numerator and denominator begin in degree one for the
width-two nome. -/
def lambdaHalfDiscriminant (tau : ℍ) : ℂ :=
  modularLambda tau / (16 * _root_.ModularForm.discriminant (halfArgument tau))

/-- The normalizing ratio has no zero on the upper half-plane. -/
theorem lambdaHalfDiscriminant_ne_zero (tau : ℍ) : lambdaHalfDiscriminant tau ≠ 0 := by
  exact div_ne_zero (modularLambda_ne_zero tau.im_pos)
    (mul_ne_zero (by norm_num) (_root_.ModularForm.discriminant_ne_zero (halfArgument tau)))

/-- Pointwise inversion of the normalizing ratio loses no information. -/
@[simp]
theorem lambdaHalfDiscriminant_mul_inv (tau : ℍ) :
    lambdaHalfDiscriminant tau * (lambdaHalfDiscriminant tau)⁻¹ = 1 :=
  mul_inv_cancel₀ (lambdaHalfDiscriminant_ne_zero tau)

/-- Conjugating an element of `Gamma(2)` by the half-scaling gives an integral determinant-one
matrix.  Its action on `tau / 2` is `(gamma tau) / 2`. -/
private def gammaHalf {gamma : SL(2, ℤ)} (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) :
    SL(2, ℤ) := by
  refine ⟨!![gamma 0 0, gamma 0 1 / 2; 2 * gamma 1 0, gamma 1 1], ?_⟩
  obtain ⟨_, hb, _, _⟩ := CongruenceSubgroup.mem_Gamma_iff_dvd.mp hgamma
  obtain ⟨b, hb⟩ := hb
  have hdet := gamma.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.det_fin_two_of, hb] at hdet ⊢
  norm_num at hdet ⊢
  nlinarith

private theorem gammaHalf_denom {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    UpperHalfPlane.denom (gammaHalf hgamma) (halfArgument tau) =
      UpperHalfPlane.denom gamma tau := by
  change (((2 * gamma 1 0 : ℤ) : ℂ) * ((tau : ℂ) / 2) + (gamma 1 1 : ℤ)) =
    (gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℤ)
  push_cast
  ring

private theorem halfArgument_smul {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    halfArgument (gamma • tau) = gammaHalf hgamma • halfArgument tau := by
  obtain ⟨_, hb, _, _⟩ := CongruenceSubgroup.mem_Gamma_iff_dvd.mp hgamma
  obtain ⟨b, hb⟩ := hb
  rw [UpperHalfPlane.ext_iff, coe_halfArgument,
    UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, coe_halfArgument]
  change (((gamma 0 0 : ℂ) * tau + gamma 0 1) /
      ((gamma 1 0 : ℂ) * tau + gamma 1 1)) / 2 =
    ((gamma 0 0 : ℂ) * ((tau : ℂ) / 2) + (gamma 0 1 / 2 : ℤ)) /
      ((2 * gamma 1 0 : ℤ) * ((tau : ℂ) / 2) + gamma 1 1)
  rw [hb]
  norm_num
  have hden := UpperHalfPlane.denom_ne_zero gamma tau
  simp only [ModularGroup.denom_apply] at hden
  field_simp [hden]

/-- The half-scaled discriminant transforms with weight twelve on `Gamma(2)`. -/
theorem discriminant_halfArgument_smul {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    _root_.ModularForm.discriminant (halfArgument (gamma • tau)) =
      UpperHalfPlane.denom gamma tau ^ 12 *
        _root_.ModularForm.discriminant (halfArgument tau) := by
  have h := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ (gammaHalf hgamma))
    (MonoidHom.mem_range.2 ⟨gammaHalf hgamma, rfl⟩) (halfArgument tau)
  change _root_.ModularForm.discriminant (gammaHalf hgamma • halfArgument tau) =
    UpperHalfPlane.denom (gammaHalf hgamma) (halfArgument tau) ^ 12 *
      _root_.ModularForm.discriminant (halfArgument tau) at h
  rw [← halfArgument_smul hgamma, gammaHalf_denom hgamma] at h
  simpa using h

/-- The ratio `lambda/(16 Delta(tau/2))` has weight minus twelve on `Gamma(2)`,
stated without negative powers. -/
theorem lambdaHalfDiscriminant_smul_mul {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    lambdaHalfDiscriminant (gamma • tau) * UpperHalfPlane.denom gamma tau ^ 12 =
      lambdaHalfDiscriminant tau := by
  rw [lambdaHalfDiscriminant, modularLambda_smul hgamma,
    discriminant_halfArgument_smul hgamma]
  have hd := UpperHalfPlane.denom_ne_zero gamma tau
  have hΔ := _root_.ModularForm.discriminant_ne_zero (halfArgument tau)
  field_simp
  rw [lambdaHalfDiscriminant]
  field_simp

/-- The integral power series of `lambda / (16 Delta(tau / 2))`.  It is the quotient of
the two degree-one Euler products after cancelling their common factor `X`. -/
def lambdaHalfDiscriminantSeries : PowerSeries ℤ :=
  let E := PowerSeries.pentagonalSeries ℤ
  let E2 := E.expand 2 two_ne_zero
  let E4 := E.expand 4 (by decide)
  (E * E4 ^ 2 * E2.invOfUnit 1 ^ 3) ^ 8 * E.invOfUnit 1 ^ 24

/-- The integral ratio series has constant coefficient one. -/
@[simp]
theorem constantCoeff_lambdaHalfDiscriminantSeries :
    PowerSeries.constantCoeff lambdaHalfDiscriminantSeries = 1 := by
  simp [lambdaHalfDiscriminantSeries, PowerSeries.constantCoeff_invOfUnit]

/-- The inverse of the ratio is again an integral analytic unit. -/
def lambdaHalfDiscriminantSeriesInv : PowerSeries ℤ :=
  lambdaHalfDiscriminantSeries.invOfUnit 1

@[simp]
theorem constantCoeff_lambdaHalfDiscriminantSeriesInv :
    PowerSeries.constantCoeff lambdaHalfDiscriminantSeriesInv = 1 := by
  simp [lambdaHalfDiscriminantSeriesInv]

/-- The two integral series are mutual inverses. -/
theorem lambdaHalfDiscriminantSeries_mul_inv :
    lambdaHalfDiscriminantSeries * lambdaHalfDiscriminantSeriesInv = 1 := by
  rw [lambdaHalfDiscriminantSeriesInv, PowerSeries.mul_invOfUnit]
  simp

/-- The analytic Euler product represented by `lambdaHalfDiscriminantSeries`. -/
private def lambdaHalfDiscriminantEuler : ℂ → ℂ :=
  (eulerFunction * (fun q : ℂ ↦ eulerFunction (q ^ 4)) ^ 2 *
    (fun q : ℂ ↦ eulerFunction (q ^ 2))⁻¹ ^ 3) ^ 8 * eulerFunction⁻¹ ^ 24

private theorem modularLambda_div_sixteen_eq_euler {tau : ℂ} (htau : 0 < tau.im) :
    modularLambda tau / 16 = cexp (Real.pi * I * tau) *
      (eulerFunction (cexp (Real.pi * I * tau)) *
        eulerFunction (cexp (Real.pi * I * tau) ^ 4) ^ 2 *
        (eulerFunction (cexp (Real.pi * I * tau) ^ 2))⁻¹ ^ 3) ^ 8 := by
  rw [modularLambda_eq_mul_tprod htau]
  set q := cexp (Real.pi * I * tau)
  have hq : ‖q‖ < 1 := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr htau
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq2 two_ne_zero
  have hne : eulerFunction (q ^ 2) ≠ 0 := by
    rw [eulerFunction_eq_tprod hq2]
    exact tprod_one_sub_pow_ne_zero hq2
  have hodd := tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq
  rw [← eulerFunction_eq_tprod hq, ← eulerFunction_eq_tprod hq2] at hodd
  have heven := tprod_one_add_pow_mul_tprod_one_sub_pow hq2
  rw [← eulerFunction_eq_tprod hq2, ← eulerFunction_eq_tprod hq4] at heven
  have heven' : (∏' n : ℕ, (1 + q ^ (2 * n + 2))) =
      eulerFunction (q ^ 4) / eulerFunction (q ^ 2) := by
    simpa only [← pow_mul, mul_add, mul_one] using (eq_div_iff hne).2 heven
  rw [(eq_div_iff hne).2 hodd.symm, heven']
  ring

private theorem lambdaHalfDiscriminant_eq_euler (tau : ℍ) :
    lambdaHalfDiscriminant tau =
      lambdaHalfDiscriminantEuler (Function.Periodic.qParam 2 tau) := by
  let q := Function.Periodic.qParam 2 (tau : ℂ)
  change lambdaHalfDiscriminant tau = lambdaHalfDiscriminantEuler q
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one two_pos tau.im_pos
  have hq0 : q ≠ 0 := by
    simp [q, Function.Periodic.qParam]
  have hE : eulerFunction q ≠ 0 := by
    rw [eulerFunction_eq_tprod hq]
    exact tprod_one_sub_pow_ne_zero hq
  have hqhalf : Function.Periodic.qParam 1 (halfArgument tau : ℂ) = q := by
    simp only [Function.Periodic.qParam, coe_halfArgument, q]
    congr 1
    norm_num
    ring
  have hDelta := discriminant_eq_qParam_mul_tprod_pow (halfArgument tau)
  simp only [_root_.ModularForm.eta_q, hqhalf] at hDelta
  rw [← eulerFunction_eq_tprod hq] at hDelta
  have hLambda := modularLambda_div_sixteen_eq_euler tau.im_pos
  rw [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_two] at hLambda
  change modularLambda tau / 16 = q *
    (eulerFunction q * eulerFunction (q ^ 4) ^ 2 *
      (eulerFunction (q ^ 2))⁻¹ ^ 3) ^ 8 at hLambda
  have hquot : modularLambda tau / (16 *
      _root_.ModularForm.discriminant (halfArgument tau)) =
      (modularLambda tau / 16) /
        _root_.ModularForm.discriminant (halfArgument tau) := by ring
  rw [lambdaHalfDiscriminant, hquot, hLambda, hDelta]
  simp only [lambdaHalfDiscriminantEuler, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
  field_simp [hq0, hE]

private theorem analyticAt_lambdaHalfDiscriminantEuler :
    AnalyticAt ℂ lambdaHalfDiscriminantEuler 0 := by
  have hE := analyticAt_eulerFunction_zero (𝕜 := ℂ)
  have hE2 := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 2
  have hE4 := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 4
  unfold lambdaHalfDiscriminantEuler
  simpa only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply] using
    (((hE.mul (hE4.pow 2)).mul ((hE2.inv (by simp)).pow 3)).pow 8).mul
      ((hE.inv (by simp)).pow 24)

private theorem cuspFunction_lambdaHalfDiscriminant_eventuallyEq :
    UpperHalfPlane.cuspFunction 2 lambdaHalfDiscriminant =ᶠ[𝓝 0]
      lambdaHalfDiscriminantEuler := by
  have hfun : lambdaHalfDiscriminant = fun tau : ℍ ↦
      lambdaHalfDiscriminantEuler (Function.Periodic.qParam 2 tau) := by
    funext tau
    exact lambdaHalfDiscriminant_eq_euler tau
  rw [hfun]
  exact TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq (by norm_num)
    analyticAt_lambdaHalfDiscriminantEuler.continuousAt

/-- The width-two cusp function of the normalizing ratio is analytic at zero. -/
theorem analyticAt_cuspFunction_lambdaHalfDiscriminant :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 lambdaHalfDiscriminant) 0 :=
  analyticAt_lambdaHalfDiscriminantEuler.congr
    cuspFunction_lambdaHalfDiscriminant_eventuallyEq.symm

/-- The integral Euler-product unit is exactly the width-two expansion of the analytic ratio. -/
theorem lambdaHalfDiscriminantSeries_map_eq_qExpansion :
    lambdaHalfDiscriminantSeries.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 lambdaHalfDiscriminant := by
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries
    analyticAt_cuspFunction_lambdaHalfDiscriminant,
    taylorSeries_congr cuspFunction_lambdaHalfDiscriminant_eventuallyEq]
  have hE := analyticAt_eulerFunction_zero (𝕜 := ℂ)
  have hE2 := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 2
  have hE4 := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 4
  have hE2inv := hE2.inv (by simp)
  have hEinv := hE.inv (by simp)
  have hLeft := (hE.mul (hE4.pow 2)).mul (hE2inv.pow 3)
  rw [lambdaHalfDiscriminantEuler, taylorSeries_mul (hLeft.pow 8) (hEinv.pow 24),
    taylorSeries_pow hLeft, taylorSeries_pow hEinv,
    taylorSeries_mul (hE.mul (hE4.pow 2)) (hE2inv.pow 3),
    taylorSeries_mul hE (hE4.pow 2), taylorSeries_pow hE4,
    taylorSeries_pow hE2inv, taylorSeries_inv hE2, taylorSeries_inv hE,
    taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow,
    taylorSeries_eulerFunction_comp_pow]
  all_goals try rw [lambdaHalfDiscriminantSeries]
  all_goals try simp only [map_mul, map_pow, map_invOfUnit_ringHom, map_expand,
    map_pentagonalSeries]
  all_goals try rw [invOfUnit_eq' _ _ (by simp), invOfUnit_eq' _ _ (by simp)]
  all_goals simp

/-- The inverse integral series is the actual width-two expansion of the reciprocal analytic
unit, not merely a formal inverse. -/
theorem lambdaHalfDiscriminantSeriesInv_map_eq_qExpansion :
    lambdaHalfDiscriminantSeriesInv.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 (fun tau ↦ (lambdaHalfDiscriminant tau)⁻¹) := by
  have hEulerInv : AnalyticAt ℂ (fun q ↦ (lambdaHalfDiscriminantEuler q)⁻¹) 0 :=
    analyticAt_lambdaHalfDiscriminantEuler.inv (by simp [lambdaHalfDiscriminantEuler])
  have heq : UpperHalfPlane.cuspFunction 2
      (fun tau ↦ (lambdaHalfDiscriminant tau)⁻¹) =ᶠ[nhds 0]
        fun q ↦ (lambdaHalfDiscriminantEuler q)⁻¹ := by
    have heqNE := (UpperHalfPlane.cuspFunction_map_eventuallyEq (·⁻¹)
      lambdaHalfDiscriminant).trans
        (cuspFunction_lambdaHalfDiscriminant_eventuallyEq.filter_mono
          nhdsWithin_le_nhds).inv
    exact UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt heqNE
      hEulerInv.continuousAt
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries (hEulerInv.congr heq.symm),
    taylorSeries_congr heq]
  change _ = taylorSeries (lambdaHalfDiscriminantEuler⁻¹) 0
  rw [taylorSeries_inv analyticAt_lambdaHalfDiscriminantEuler]
  all_goals try rw [lambdaHalfDiscriminantSeriesInv, map_invOfUnit_ringHom]
  all_goals try rw [invOfUnit_eq' _ _ (by simp)]
  all_goals try rw [lambdaHalfDiscriminantSeries_map_eq_qExpansion,
      TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries
        analyticAt_cuspFunction_lambdaHalfDiscriminant,
      taylorSeries_congr cuspFunction_lambdaHalfDiscriminant_eventuallyEq]
  simp [lambdaHalfDiscriminantEuler]

/-- The Euler-product germ of the level-one discriminant. -/
private def discriminantEuler (q : ℂ) : ℂ :=
  q * eulerFunction q ^ 24

private theorem discriminant_eq_euler (tau : ℍ) :
    _root_.ModularForm.discriminant tau =
      discriminantEuler (Function.Periodic.qParam 1 tau) := by
  have hq := Function.Periodic.norm_qParam_lt_one one_pos tau.im_pos
  rw [discriminant_eq_qParam_mul_tprod_pow tau, ← eulerFunction_eq_tprod hq]
  rfl

private theorem analyticAt_discriminantEuler :
    AnalyticAt ℂ discriminantEuler 0 := by
  exact analyticAt_id.mul (analyticAt_eulerFunction_zero.pow 24)

private theorem cuspFunction_discriminant_eventuallyEq :
    UpperHalfPlane.cuspFunction 1 _root_.ModularForm.discriminant =ᶠ[nhds 0]
      discriminantEuler := by
  have hfun : _root_.ModularForm.discriminant = fun tau : ℍ ↦
      discriminantEuler (Function.Periodic.qParam 1 tau) := by
    funext tau
    exact discriminant_eq_euler tau
  rw [hfun]
  exact TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq one_pos
    analyticAt_discriminantEuler.continuousAt

private theorem discriminantIntegralSeries_map_eq_qExpansion_one :
    (PowerSeries.X * (PowerSeries.pentagonalSeries ℤ) ^ 24).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant := by
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries
    (analyticAt_discriminantEuler.congr cuspFunction_discriminant_eventuallyEq.symm),
    taylorSeries_congr cuspFunction_discriminant_eventuallyEq]
  change _ = taylorSeries ((fun z : ℂ => z) * eulerFunction ^ (24 : ℕ)) 0
  rw [map_mul, map_pow, taylorSeries_mul analyticAt_id
      (analyticAt_eulerFunction_zero.pow 24), taylorSeries_id,
    taylorSeries_pow analyticAt_eulerFunction_zero, taylorSeries_eulerFunction]
  simp

/-! ## The explicit complementary weight -/

/-- The small exponent of `E₄` used for a half-weight residue modulo six. -/
private def complementE4Exponent (t : ℤ) : ℕ :=
  if (-t) % 6 = 1 then 2
  else if (-t) % 6 = 2 then 1
  else if (-t) % 6 = 4 then 2
  else if (-t) % 6 = 5 then 1
  else 0

/-- The small exponent of `E₆` used for a half-weight residue modulo six. -/
private def complementE6Exponent (t : ℤ) : ℕ :=
  if (-t) % 6 = 1 then 1
  else if (-t) % 6 = 3 then 1
  else if (-t) % 6 = 5 then 1
  else 0

/-- The extra discriminant power needed for negative half-weights. -/
private def complementDiscriminantExponent (t : ℤ) : ℕ :=
  (-t).toNat

/-- Explicit data for an auxiliary scalar modular form of weight `kPrime` such that `k + kPrime`
is a nonnegative multiple of twelve. -/
structure WeightComplement (k : ℤ) where
  /-- Exponent of `E₄`. -/
  e4 : ℕ
  /-- Exponent of `E₆`. -/
  e6 : ℕ
  /-- Exponent of `Δ`. -/
  delta : ℕ
  /-- The quotient `(k + kPrime) / 12`. -/
  ell : ℕ
  /-- The auxiliary weight. -/
  kPrime : ℤ
  kPrime_eq : kPrime = 4 * e4 + 6 * e6 + 12 * delta
  add_weight_eq : k + kPrime = 12 * ell

/-- The explicit complementary-weight choice for an even weight. -/
def weightComplement (k : ℤ) (hk : Even k) : WeightComplement k := by
  let t := k / 2
  let a := complementE4Exponent t
  let b := complementE6Exponent t
  let r := complementDiscriminantExponent t
  let kp : ℤ := 4 * a + 6 * b + 12 * r
  let ell : ℕ := Int.toNat ((t + t + kp) / 12)
  refine ⟨a, b, r, ell, kp, rfl, ?_⟩
  have hkt : k = t + t := by
    obtain ⟨u, rfl⟩ := hk
    change u + u = (u + u) / 2 + (u + u) / 2
    have hu : (u + u) / 2 = u := by omega
    rw [hu]
  have hs0 : 0 ≤ (-t) % 6 := Int.emod_nonneg _ (by norm_num)
  have hs6 : (-t) % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
  rw [hkt]
  interval_cases hs : (-t) % 6 <;>
    simp [a, b, r, kp, ell, complementE4Exponent, complementE6Exponent,
      complementDiscriminantExponent, hs] <;> omega

/-- The selected auxiliary weight is nonnegative. -/
theorem weightComplement_kPrime_nonneg (k : ℤ) (hk : Even k) :
    0 ≤ (weightComplement k hk).kPrime := by
  rw [(weightComplement k hk).kPrime_eq]
  positivity

/-- The selected auxiliary weight is bounded explicitly in terms of `|k / 2|`. -/
theorem weightComplement_kPrime_le (k : ℤ) (hk : Even k) :
    (weightComplement k hk).kPrime ≤ 14 + 12 * (k / 2).natAbs := by
  obtain ⟨t, rfl⟩ := hk
  have hhalf : (t + t) / 2 = t := by omega
  have hs0 : 0 ≤ (-t) % 6 := Int.emod_nonneg _ (by norm_num)
  have hs6 : (-t) % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
  by_cases ht : t < 0
  · have hneg : 0 ≤ -t := by omega
    interval_cases hs : (-t) % 6 <;>
      simp [weightComplement, complementE4Exponent, complementE6Exponent,
        complementDiscriminantExponent, hhalf, hs, Int.toNat_of_nonneg hneg,
        Int.ofNat_natAbs_of_nonpos (by omega : t ≤ 0)]
  · have ht0 : 0 ≤ t := by omega
    interval_cases hs : (-t) % 6 <;>
      simp [weightComplement, complementE4Exponent, complementE6Exponent,
        complementDiscriminantExponent, hhalf, hs, Int.toNat_of_nonpos (by omega : -t ≤ 0),
        Int.natAbs_of_nonneg ht0] <;> omega

@[simp]
theorem weightComplement_zero :
    let c := weightComplement 0 (by simp)
    c.e4 = 0 ∧ c.e6 = 0 ∧ c.delta = 0 ∧ c.kPrime = 0 ∧ c.ell = 0 := by
  norm_num [weightComplement, complementE4Exponent, complementE6Exponent,
    complementDiscriminantExponent]

@[simp]
theorem weightComplement_neg_twelve :
    let c := weightComplement (-12) (by norm_num)
    c.e4 = 0 ∧ c.e6 = 0 ∧ c.delta = 6 ∧ c.kPrime = 72 ∧ c.ell = 5 := by
  norm_num [weightComplement, complementE4Exponent, complementE6Exponent,
    complementDiscriminantExponent]

@[simp]
theorem weightComplement_two :
    let c := weightComplement 2 (by norm_num)
    c.e4 = 1 ∧ c.e6 = 1 ∧ c.delta = 0 ∧ c.kPrime = 10 ∧ c.ell = 1 := by
  norm_num [weightComplement, complementE4Exponent, complementE6Exponent,
    complementDiscriminantExponent]

/-! ## The scalar normalizing factor -/

/-- The explicitly selected product `E4 ^ a * E6 ^ b * Delta ^ r`.  Its zeros are retained:
normalization never treats this function as a pointwise unit. -/
def auxiliaryFactor {k : ℤ} (c : WeightComplement k) (tau : ℍ) : ℂ :=
  _root_.ModularForm.E₄ tau ^ c.e4 * _root_.ModularForm.E₆ tau ^ c.e6 *
    _root_.ModularForm.discriminant tau ^ c.delta

private theorem e4_smul (gamma : SL(2, ℤ)) (tau : ℍ) :
    _root_.ModularForm.E₄ (gamma • tau) = UpperHalfPlane.denom gamma tau ^ 4 *
      _root_.ModularForm.E₄ tau := by
  have h := SlashInvariantForm.slash_action_eqn' _root_.ModularForm.E₄
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ gamma)
    (MonoidHom.mem_range.2 ⟨gamma, rfl⟩) tau
  change _root_.ModularForm.E₄ (gamma • tau) =
    UpperHalfPlane.denom gamma tau ^ 4 * _root_.ModularForm.E₄ tau at h
  exact h

private theorem e6_smul (gamma : SL(2, ℤ)) (tau : ℍ) :
    _root_.ModularForm.E₆ (gamma • tau) = UpperHalfPlane.denom gamma tau ^ 6 *
      _root_.ModularForm.E₆ tau := by
  have h := SlashInvariantForm.slash_action_eqn' _root_.ModularForm.E₆
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ gamma)
    (MonoidHom.mem_range.2 ⟨gamma, rfl⟩) tau
  change _root_.ModularForm.E₆ (gamma • tau) =
    UpperHalfPlane.denom gamma tau ^ 6 * _root_.ModularForm.E₆ tau at h
  exact h

private theorem discriminant_smul (gamma : SL(2, ℤ)) (tau : ℍ) :
    _root_.ModularForm.discriminant (gamma • tau) = UpperHalfPlane.denom gamma tau ^ 12 *
      _root_.ModularForm.discriminant tau := by
  have h := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ gamma)
    (MonoidHom.mem_range.2 ⟨gamma, rfl⟩) tau
  change _root_.ModularForm.discriminant (gamma • tau) =
    UpperHalfPlane.denom gamma tau ^ 12 * _root_.ModularForm.discriminant tau at h
  exact h

/-- The selected auxiliary product has its advertised nonnegative weight. -/
theorem auxiliaryFactor_smul {k : ℤ} (c : WeightComplement k) (gamma : SL(2, ℤ)) (tau : ℍ) :
    auxiliaryFactor c (gamma • tau) =
      UpperHalfPlane.denom gamma tau ^ (4 * c.e4 + 6 * c.e6 + 12 * c.delta) *
        auxiliaryFactor c tau := by
  rw [auxiliaryFactor, auxiliaryFactor, e4_smul, e6_smul, discriminant_smul]
  simp only [mul_pow, ← pow_mul]
  ring

/-- The scalar factor which changes weight `k` to weight zero on `Gamma(2)`. -/
def normalizationFactor (k : ℤ) (hk : Even k) (tau : ℍ) : ℂ :=
  let c := weightComplement k hk
  auxiliaryFactor c tau * lambdaHalfDiscriminant tau ^ c.ell

/-- The complete factor has the complementary auxiliary weight on one side and the cancelling
multiple of twelve on the other. -/
theorem normalizationFactor_smul_mul {k : ℤ} (hk : Even k) {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    normalizationFactor k hk (gamma • tau) *
        UpperHalfPlane.denom gamma tau ^ (12 * (weightComplement k hk).ell) =
      UpperHalfPlane.denom gamma tau ^
          (4 * (weightComplement k hk).e4 + 6 * (weightComplement k hk).e6 +
            12 * (weightComplement k hk).delta) * normalizationFactor k hk tau := by
  let c := weightComplement k hk
  change (auxiliaryFactor c (gamma • tau) * lambdaHalfDiscriminant (gamma • tau) ^ c.ell) *
      UpperHalfPlane.denom gamma tau ^ (12 * c.ell) =
    UpperHalfPlane.denom gamma tau ^ (4 * c.e4 + 6 * c.e6 + 12 * c.delta) *
      (auxiliaryFactor c tau * lambdaHalfDiscriminant tau ^ c.ell)
  rw [auxiliaryFactor_smul]
  have hpow := congrArg (fun z : ℂ ↦ z ^ c.ell)
    (lambdaHalfDiscriminant_smul_mul hgamma tau)
  rw [mul_pow, ← pow_mul] at hpow
  rw [← hpow]
  ring

/-- Multiplying a component by the normalization factor makes it invariant whenever its
weight factor is the complementary factor specified by `WeightComplement`. -/
theorem normalizationFactor_mul_component_smul {k : ℤ} (hk : Even k) (f : ℍ → ℂ)
    {gamma : SL(2, ℤ)} (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ)
    (hf : f (gamma • tau) * UpperHalfPlane.denom gamma tau ^
          (4 * (weightComplement k hk).e4 + 6 * (weightComplement k hk).e6 +
            12 * (weightComplement k hk).delta) =
        UpperHalfPlane.denom gamma tau ^ (12 * (weightComplement k hk).ell) * f tau) :
    normalizationFactor k hk (gamma • tau) * f (gamma • tau) =
      normalizationFactor k hk tau * f tau := by
  let A := UpperHalfPlane.denom gamma tau ^ (12 * (weightComplement k hk).ell)
  let B := UpperHalfPlane.denom gamma tau ^
    (4 * (weightComplement k hk).e4 + 6 * (weightComplement k hk).e6 +
      12 * (weightComplement k hk).delta)
  have hA : A ≠ 0 := pow_ne_zero _ (UpperHalfPlane.denom_ne_zero gamma tau)
  have hB : B ≠ 0 := pow_ne_zero _ (UpperHalfPlane.denom_ne_zero gamma tau)
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  calc
    _ = (normalizationFactor k hk (gamma • tau) * A) * (f (gamma • tau) * B) := by ring
    _ = (B * normalizationFactor k hk tau) * (A * f tau) := by
      rw [normalizationFactor_smul_mul hk hgamma, hf]
    _ = _ := by ring

/-- In the usual integer-weight formulation, multiplying a weight-`k` component by the
normalization factor makes it invariant on `Gamma(2)`. -/
theorem normalizationFactor_mul_component_smul_of_weight {k : ℤ} (hk : Even k)
    (f : ℍ → ℂ) {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ)
    (hf : f (gamma • tau) = UpperHalfPlane.denom gamma tau ^ k * f tau) :
    normalizationFactor k hk (gamma • tau) * f (gamma • tau) =
      normalizationFactor k hk tau * f tau := by
  let c := weightComplement k hk
  let n := 4 * c.e4 + 6 * c.e6 + 12 * c.delta
  have hd := UpperHalfPlane.denom_ne_zero gamma tau
  have hexp : k + (n : ℤ) = 12 * (c.ell : ℤ) := by
    rw [show (n : ℤ) = c.kPrime by
      exact c.kPrime_eq.symm]
    exact c.add_weight_eq
  have hpow : UpperHalfPlane.denom gamma tau ^ k * UpperHalfPlane.denom gamma tau ^ n =
      UpperHalfPlane.denom gamma tau ^ (k + (n : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hd]
  apply normalizationFactor_mul_component_smul hk f hgamma tau
  change f (gamma • tau) * UpperHalfPlane.denom gamma tau ^
      n =
    UpperHalfPlane.denom gamma tau ^ (12 * c.ell) * f tau
  rw [hf]
  calc
    _ = (UpperHalfPlane.denom gamma tau ^ k * UpperHalfPlane.denom gamma tau ^ n) *
        f tau := by ring
    _ = UpperHalfPlane.denom gamma tau ^ (k + (n : ℤ)) * f tau := by rw [hpow]
    _ = UpperHalfPlane.denom gamma tau ^ (12 * (c.ell : ℤ)) * f tau := by rw [hexp]
    _ = _ := by norm_cast

/-- The normalizing factor itself has weight `-k` on `Gamma(2)`. -/
theorem normalizationFactor_smul_zpow {k : ℤ} (hk : Even k) {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    normalizationFactor k hk (gamma • tau) * UpperHalfPlane.denom gamma tau ^ k =
      normalizationFactor k hk tau := by
  let c := weightComplement k hk
  let n : ℕ := 4 * c.e4 + 6 * c.e6 + 12 * c.delta
  have hd := UpperHalfPlane.denom_ne_zero gamma tau
  have hn : (n : ℤ) = c.kPrime := c.kPrime_eq.symm
  have hexp : k + (n : ℤ) = 12 * (c.ell : ℤ) := by
    rw [hn]
    exact c.add_weight_eq
  have hpow : UpperHalfPlane.denom gamma tau ^ k * UpperHalfPlane.denom gamma tau ^ n =
      UpperHalfPlane.denom gamma tau ^ (12 * c.ell) := by
    rw [← zpow_natCast, ← zpow_add₀ hd, hexp]
    norm_cast
  apply mul_right_cancel₀ (pow_ne_zero n hd)
  calc
    _ = normalizationFactor k hk (gamma • tau) *
        (UpperHalfPlane.denom gamma tau ^ k * UpperHalfPlane.denom gamma tau ^ n) := by ring
    _ = normalizationFactor k hk (gamma • tau) *
        UpperHalfPlane.denom gamma tau ^ (12 * c.ell) := by rw [hpow]
    _ = UpperHalfPlane.denom gamma tau ^ n * normalizationFactor k hk tau := by
      simpa [c, n] using normalizationFactor_smul_mul hk hgamma tau
    _ = _ := by ring

private theorem mdifferentiable_halfArgument :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun tau : ℍ ↦ halfArgument tau) := by
  intro tau
  have harg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z : ℍ ↦ (z : ℂ) / 2) tau :=
    (differentiableAt_id.div_const (2 : ℂ)).mdifferentiableAt.comp tau tau.mdifferentiable_coe
  have him : 0 < (((tau : ℂ) / 2).im) := by simpa using tau.im_pos
  have hcomp := (UpperHalfPlane.mdifferentiableAt_ofComplex him).comp tau harg
  have heq : (UpperHalfPlane.ofComplex ∘ fun z : ℍ ↦ (z : ℂ) / 2) = halfArgument := by
    funext z
    apply UpperHalfPlane.ext
    have hz : 0 < (((z : ℂ) / 2).im) := by simpa using z.im_pos
    rw [show ((UpperHalfPlane.ofComplex ∘ fun w : ℍ ↦ (w : ℂ) / 2) z : ℍ) =
      UpperHalfPlane.ofComplex ((z : ℂ) / 2) by rfl]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    rfl
  rw [← heq]
  exact hcomp

/-- The half-discriminant ratio is holomorphic on the upper half-plane. -/
theorem mdifferentiable_lambdaHalfDiscriminant :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) lambdaHalfDiscriminant := by
  exact mdifferentiable_modularLambda.div
    (mdifferentiable_const.mul
      (CuspForm.discriminant.holo'.comp mdifferentiable_halfArgument))
    (fun tau ↦ mul_ne_zero (by norm_num)
      (_root_.ModularForm.discriminant_ne_zero (halfArgument tau)))

/-- The selected auxiliary scalar is holomorphic. -/
theorem mdifferentiable_auxiliaryFactor {k : ℤ} (c : WeightComplement k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (auxiliaryFactor c) := by
  exact ((_root_.ModularForm.E₄.holo'.pow c.e4).mul
    (_root_.ModularForm.E₆.holo'.pow c.e6)).mul
      (CuspForm.discriminant.holo'.pow c.delta)

/-- The complete normalizing scalar is holomorphic. -/
theorem mdifferentiable_normalizationFactor (k : ℤ) (hk : Even k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (normalizationFactor k hk) := by
  exact (mdifferentiable_auxiliaryFactor (weightComplement k hk)).mul
    (mdifferentiable_lambdaHalfDiscriminant.pow (weightComplement k hk).ell)

private theorem function_pow_ne_zero {f : ℍ → ℂ} (hf : f ≠ 0) (n : ℕ) :
    (fun tau ↦ f tau ^ n) ≠ 0 := by
  intro h
  apply hf
  funext tau
  by_contra htau
  exact pow_ne_zero n htau (by simpa using congrFun h tau)

private theorem e4_function_ne_zero : (fun tau : ℍ ↦ _root_.ModularForm.E₄ tau) ≠ 0 := by
  intro h
  apply EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by norm_num)
  ext tau
  simpa using congrFun h tau

private theorem e6_function_ne_zero : (fun tau : ℍ ↦ _root_.ModularForm.E₆ tau) ≠ 0 := by
  intro h
  apply EisensteinSeries.E_ne_zero (k := 6) (by norm_num) (by norm_num)
  ext tau
  simpa using congrFun h tau

private theorem discriminant_function_ne_zero :
    (fun tau : ℍ ↦ _root_.ModularForm.discriminant tau) ≠ 0 := by
  intro h
  exact _root_.ModularForm.discriminant_ne_zero UpperHalfPlane.I (congrFun h UpperHalfPlane.I)

/-- Although the auxiliary product may have zeros, it is not the zero global function. -/
theorem auxiliaryFactor_ne_zero {k : ℤ} (c : WeightComplement k) :
    auxiliaryFactor c ≠ 0 := by
  have h4 := function_pow_ne_zero e4_function_ne_zero c.e4
  have h6 := function_pow_ne_zero e6_function_ne_zero c.e6
  have hΔ := function_pow_ne_zero discriminant_function_ne_zero c.delta
  intro h
  have h46 : (fun tau : ℍ ↦ _root_.ModularForm.E₄ tau ^ c.e4 *
      _root_.ModularForm.E₆ tau ^ c.e6) = 0 ∨
      (fun tau : ℍ ↦ _root_.ModularForm.discriminant tau ^ c.delta) = 0 :=
    (UpperHalfPlane.mul_eq_zero_iff
      ((_root_.ModularForm.E₄.holo'.pow c.e4).mul
        (_root_.ModularForm.E₆.holo'.pow c.e6))
      (CuspForm.discriminant.holo'.pow c.delta)).mp (by
        change (fun tau : ℍ ↦ _root_.ModularForm.E₄ tau ^ c.e4 *
          _root_.ModularForm.E₆ tau ^ c.e6 *
          _root_.ModularForm.discriminant tau ^ c.delta) = 0 at h
        exact h)
  rcases h46 with h46 | hΔ0
  · rcases (UpperHalfPlane.mul_eq_zero_iff (_root_.ModularForm.E₄.holo'.pow c.e4)
        (_root_.ModularForm.E₆.holo'.pow c.e6)).mp h46 with h4z | h6z
    · exact h4 h4z
    · exact h6 h6z
  · exact hΔ hΔ0

/-- The zeros of the complete factor are exactly the zeros of the auxiliary product `g`.
The half-discriminant power contributes no zeros. -/
theorem normalizationFactor_eq_zero_iff {k : ℤ} (hk : Even k) (tau : ℍ) :
    normalizationFactor k hk tau = 0 ↔
      auxiliaryFactor (weightComplement k hk) tau = 0 := by
  simp only [normalizationFactor]
  exact mul_eq_zero_iff_right
    (pow_ne_zero _ (lambdaHalfDiscriminant_ne_zero tau))

/-- The complete scalar factor is nonzero as a global holomorphic function, even though its
auxiliary factor can vanish at individual points. -/
theorem normalizationFactor_ne_zero (k : ℤ) (hk : Even k) :
    normalizationFactor k hk ≠ 0 := by
  intro h
  apply auxiliaryFactor_ne_zero (weightComplement k hk)
  funext tau
  exact (normalizationFactor_eq_zero_iff hk tau).mp (congrFun h tau)

/-- Holomorphic scalar-valued functions on the upper half-plane. -/
def holomorphicFunctions : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f}
  zero_mem' := mdifferentiable_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Multiplication by the complete normalizing scalar, as a complex-linear map on holomorphic
functions. -/
def normalizationLinearMap (k : ℤ) (hk : Even k) :
    holomorphicFunctions →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := normalizationFactor k hk * (f : ℍ → ℂ)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_comm, mul_left_comm]

/-- Global analytic cancellation: normalization is complex-linearly injective. -/
theorem normalizationLinearMap_injective (k : ℤ) (hk : Even k) :
    Function.Injective (normalizationLinearMap k hk) := by
  intro f g hfg
  apply Subtype.ext
  rw [← sub_eq_zero]
  have hmul : normalizationFactor k hk * ((f : ℍ → ℂ) - (g : ℍ → ℂ)) = 0 := by
    change normalizationFactor k hk * (f : ℍ → ℂ) =
      normalizationFactor k hk * (g : ℍ → ℂ) at hfg
    ext tau
    have htau := congrFun hfg tau
    change normalizationFactor k hk tau * (f : ℍ → ℂ) tau =
      normalizationFactor k hk tau * (g : ℍ → ℂ) tau at htau
    simpa [Pi.sub_apply, mul_sub] using sub_eq_zero.mpr htau
  rcases (UpperHalfPlane.mul_eq_zero_iff (mdifferentiable_normalizationFactor k hk)
      (f.property.sub g.property)).mp hmul with hfactor | hfg0
  · exact (normalizationFactor_ne_zero k hk hfactor).elim
  · exact hfg0

/-- A nonzero holomorphic selected component remains nonzero after normalization. -/
theorem normalizationLinearMap_ne_zero {k : ℤ} {hk : Even k}
    (f : holomorphicFunctions) (hf : f ≠ 0) : normalizationLinearMap k hk f ≠ 0 := by
  intro hzero
  apply hf
  apply normalizationLinearMap_injective k hk
  simpa using hzero

/-! ## Actual vector-valued normalization -/

/-- An actual vector-valued weak modular form: every scalar component is holomorphic and has
exponential growth at every cusp, and the vector transforms through the specified arbitrary
representation. -/
structure IsVectorValuedWeakForm (V : Type*) [AddCommMonoid V] [Module ℂ V]
    (rho : Representation ℂ SL(2, ℤ) V) (k : ℤ) (F : ℍ → V) : Prop where
  component_mdifferentiable : ∀ ell : V →ₗ[ℂ] ℂ,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun tau ↦ ell (F tau))
  transform : ∀ gamma : SL(2, ℤ), ∀ tau : ℍ,
    F (gamma • tau) = UpperHalfPlane.denom gamma tau ^ k • rho gamma (F tau)
  component_exists_isBigO_exp : ∀ ell : V →ₗ[ℂ] ℂ, ∀ gamma : SL(2, ℤ), ∃ C : ℝ,
    (fun tau ↦ UpperHalfPlane.denom gamma tau ^ (-k) * ell (F (gamma • tau)))
      =O[UpperHalfPlane.atImInfty] fun tau ↦ Real.exp (C * tau.im)

/-- The normalized vector-valued function. -/
def normalizedVector {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (k : ℤ) (hk : Even k) (F : ℍ → V) (tau : ℍ) : V :=
  normalizationFactor k hk tau • F tau

/-- Restricting to `Gamma(2)`, normalization has weight zero and retains the same arbitrary
representation. -/
theorem normalizedVector_smul {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {rho : Representation ℂ SL(2, ℤ) V} {k : ℤ} (hk : Even k) {F : ℍ → V}
    (hF : IsVectorValuedWeakForm V rho k F) {gamma : SL(2, ℤ)}
    (hgamma : gamma ∈ CongruenceSubgroup.Gamma 2) (tau : ℍ) :
    normalizedVector k hk F (gamma • tau) = rho gamma (normalizedVector k hk F tau) := by
  rw [normalizedVector, normalizedVector, hF.transform]
  rw [smul_smul, normalizationFactor_smul_zpow hk hgamma]
  exact (map_smul (rho gamma) _ _).symm

/-- Every selected component of the normalized vector is holomorphic. -/
theorem normalizedVector_component_mdifferentiable {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {rho : Representation ℂ SL(2, ℤ) V} {k : ℤ} (hk : Even k) {F : ℍ → V}
    (hF : IsVectorValuedWeakForm V rho k F) (ell : V →ₗ[ℂ] ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun tau ↦ ell (normalizedVector k hk F tau)) := by
  have hprod := (mdifferentiable_normalizationFactor k hk).mul
    (hF.component_mdifferentiable ell)
  convert hprod using 1
  funext tau
  simp [normalizedVector]

/-- Actual exponential growth and period two give the selected component a genuine Laurent
expansion, rather than merely a formal coefficient sequence. -/
theorem selectedComponent_meromorphicAt_cuspFunction {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {rho : Representation ℂ SL(2, ℤ) V} {k : ℤ} {F : ℍ → V}
    (hF : IsVectorValuedWeakForm V rho k F) (ell : V →ₗ[ℂ] ℂ)
    (hper : Function.Periodic ((fun tau : ℍ ↦ ell (F tau)) ∘
      UpperHalfPlane.ofComplex) 2) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 2 (fun tau ↦ ell (F tau))) 0 := by
  obtain ⟨C, hC⟩ := hF.component_exists_isBigO_exp ell 1
  apply TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp
    (by norm_num) hper
    (Filter.Eventually.of_forall fun tau ↦ hF.component_mdifferentiable ell tau)
  simpa using hC

/-- If an original selected component is not the zero function, its normalized component is
also not the zero function.  Zeros of the auxiliary factor at isolated points do not obstruct
this global analytic cancellation. -/
theorem normalizedVector_component_ne_zero {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {rho : Representation ℂ SL(2, ℤ) V} {k : ℤ} (hk : Even k) {F : ℍ → V}
    (hF : IsVectorValuedWeakForm V rho k F) (ell : V →ₗ[ℂ] ℂ)
    (hselected : (fun tau : ℍ ↦ ell (F tau)) ≠ 0) :
    (fun tau : ℍ ↦ ell (normalizedVector k hk F tau)) ≠ 0 := by
  let f : holomorphicFunctions :=
    ⟨fun tau ↦ ell (F tau), hF.component_mdifferentiable ell⟩
  have hf : f ≠ 0 := by
    intro hf0
    apply hselected
    exact congrArg Subtype.val hf0
  have hn := normalizationLinearMap_ne_zero (k := k) (hk := hk) f hf
  intro hzero
  apply hn
  change normalizationFactor k hk * (f : ℍ → ℂ) = 0
  funext tau
  have htau := congrFun hzero tau
  simpa [f, normalizedVector] using htau

/-- Away from the zeros of the selected auxiliary product, multiplying by the normalization
factor can be undone pointwise.  No nonvanishing claim is made at those auxiliary zeros. -/
theorem normalizationFactor_mul_component_div {k : ℤ} (hk : Even k) (f : ℍ → ℂ) (tau : ℍ)
    (hfactor : normalizationFactor k hk tau ≠ 0) :
    normalizationFactor k hk tau * f tau / normalizationFactor k hk tau = f tau := by
  field_simp

/-- The integral width-one series of `E4`. -/
def e4IntegralSeries : PowerSeries ℤ :=
  1 + 240 * TauCeti.divisorSumSeries 3

/-- The integral width-one series of `E6`. -/
def e6IntegralSeries : PowerSeries ℤ :=
  1 - 504 * TauCeti.divisorSumSeries 5

/-- The integral width-two series of `Delta(tau)`.  In the nome `exp (pi i tau)`, it begins
with `q ^ 2`; this differs from `Delta(tau / 2)`, which begins with `q`. -/
def discriminantWidthTwoSeries : PowerSeries ℤ :=
  (PowerSeries.X * (PowerSeries.pentagonalSeries ℤ) ^ 24).expand 2 two_ne_zero

private theorem analyticAt_cuspFunction_e4_two :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 _root_.ModularForm.E₄) 0 :=
  by
    simpa only [Nat.cast_ofNat, mul_one] using
      (TauCeti.analyticAt_cuspFunction_nat_mul (h := 1) (m := 2)
        one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₄
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₄ one_pos
      one_mem_strictPeriods_SL))

private theorem analyticAt_cuspFunction_e6_two :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 _root_.ModularForm.E₆) 0 :=
  by
    simpa only [Nat.cast_ofNat, mul_one] using
      (TauCeti.analyticAt_cuspFunction_nat_mul (h := 1) (m := 2)
        one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₆
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₆ one_pos
      one_mem_strictPeriods_SL))

private theorem analyticAt_cuspFunction_discriminant_two :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 _root_.ModularForm.discriminant) 0 :=
  by
    change AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 (⇑CuspForm.discriminant)) 0
    simpa only [Nat.cast_ofNat, mul_one] using
      (TauCeti.analyticAt_cuspFunction_nat_mul (h := 1) (m := 2)
        one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL))

private theorem e4IntegralSeries_map_eq_qExpansion_two :
    (e4IntegralSeries.expand 2 two_ne_zero).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 _root_.ModularForm.E₄ := by
  rw [PowerSeries.map_expand, e4IntegralSeries]
  have htwo := TauCeti.qExpansion_nat_mul (h := 1) (m := 2)
    one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₄
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₄ one_pos
      one_mem_strictPeriods_SL)
  rw [← qExpansion_E₄_eq]
  simpa using htwo.symm

private theorem e6IntegralSeries_map_eq_qExpansion_two :
    (e6IntegralSeries.expand 2 two_ne_zero).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 _root_.ModularForm.E₆ := by
  rw [PowerSeries.map_expand, e6IntegralSeries]
  have htwo := TauCeti.qExpansion_nat_mul (h := 1) (m := 2)
    one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex _root_.ModularForm.E₆
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₆ one_pos
      one_mem_strictPeriods_SL)
  rw [← qExpansion_E₆_eq]
  simpa using htwo.symm

private theorem discriminantWidthTwoSeries_map_eq_qExpansion :
    discriminantWidthTwoSeries.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 _root_.ModularForm.discriminant := by
  rw [discriminantWidthTwoSeries, PowerSeries.map_expand,
    discriminantIntegralSeries_map_eq_qExpansion_one]
  have htwo := TauCeti.qExpansion_nat_mul (h := 1) (m := 2)
    one_ne_zero two_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL)
  simpa using htwo.symm

private theorem analyticAt_cuspFunction_mul {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 f) 0)
    (hg : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 g) 0) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (f * g)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

private theorem analyticAt_cuspFunction_pow {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 f) 0) (n : ℕ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (f ^ n)) 0 := by
  rw [UpperHalfPlane.cuspFunction_pow hf.continuousAt n]
  exact hf.pow n

private theorem analyticAt_cuspFunction_auxiliaryFactor {k : ℤ} (c : WeightComplement k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (auxiliaryFactor c)) 0 := by
  have hfun : auxiliaryFactor c =
      (_root_.ModularForm.E₄ : ℍ → ℂ) ^ c.e4 *
        (_root_.ModularForm.E₆ : ℍ → ℂ) ^ c.e6 *
          (_root_.ModularForm.discriminant : ℍ → ℂ) ^ c.delta := by
    funext tau
    simp only [auxiliaryFactor, Pi.mul_apply, Pi.pow_apply]
  rw [hfun]
  exact analyticAt_cuspFunction_mul
      (analyticAt_cuspFunction_mul
        (analyticAt_cuspFunction_pow analyticAt_cuspFunction_e4_two c.e4)
        (analyticAt_cuspFunction_pow analyticAt_cuspFunction_e6_two c.e6))
      (analyticAt_cuspFunction_pow analyticAt_cuspFunction_discriminant_two c.delta)

/-- The integral series of the selected auxiliary factor. -/
def auxiliaryFactorSeries {k : ℤ} (c : WeightComplement k) : PowerSeries ℤ :=
  (e4IntegralSeries.expand 2 two_ne_zero) ^ c.e4 *
    (e6IntegralSeries.expand 2 two_ne_zero) ^ c.e6 *
      discriminantWidthTwoSeries ^ c.delta

/-- Scalar extension of the selected integral auxiliary product is its actual width-two
q-expansion. -/
theorem auxiliaryFactorSeries_map_eq_qExpansion {k : ℤ} (c : WeightComplement k) :
    (auxiliaryFactorSeries c).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 (auxiliaryFactor c) := by
  have he4 := analyticAt_cuspFunction_pow analyticAt_cuspFunction_e4_two c.e4
  have he6 := analyticAt_cuspFunction_pow analyticAt_cuspFunction_e6_two c.e6
  have hdelta :=
    analyticAt_cuspFunction_pow analyticAt_cuspFunction_discriminant_two c.delta
  rw [auxiliaryFactorSeries, map_mul, map_mul, map_pow, map_pow, map_pow,
    e4IntegralSeries_map_eq_qExpansion_two, e6IntegralSeries_map_eq_qExpansion_two,
    discriminantWidthTwoSeries_map_eq_qExpansion]
  change _ = UpperHalfPlane.qExpansion 2
    ((_root_.ModularForm.E₄ : ℍ → ℂ) ^ c.e4 *
      (_root_.ModularForm.E₆ : ℍ → ℂ) ^ c.e6 *
        (_root_.ModularForm.discriminant : ℍ → ℂ) ^ c.delta)
  rw [UpperHalfPlane.qExpansion_mul
      (analyticAt_cuspFunction_mul he4 he6) hdelta,
    UpperHalfPlane.qExpansion_mul he4 he6,
    UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_e4_two,
    UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_e6_two,
    UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_discriminant_two]

/-- The integral series of the complete weight-normalizing factor. -/
def normalizationFactorSeries (k : ℤ) (hk : Even k) : PowerSeries ℤ :=
  let c := weightComplement k hk
  auxiliaryFactorSeries c * lambdaHalfDiscriminantSeries ^ c.ell

/-- After scalar extension to `ℂ`, the ratio part of the selected integral normalizing series
is exactly the analytic width-two `q`-expansion proved above. -/
theorem normalizationFactorSeries_map (k : ℤ) (hk : Even k) :
    (normalizationFactorSeries k hk).map (Int.castRingHom ℂ) =
      (auxiliaryFactorSeries (weightComplement k hk)).map (Int.castRingHom ℂ) *
        UpperHalfPlane.qExpansion 2 lambdaHalfDiscriminant ^ (weightComplement k hk).ell := by
  rw [normalizationFactorSeries, map_mul, map_pow,
    lambdaHalfDiscriminantSeries_map_eq_qExpansion]

/-- The complete normalization factor is analytic at the width-two cusp. -/
theorem analyticAt_cuspFunction_normalizationFactor (k : ℤ) (hk : Even k) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (normalizationFactor k hk)) 0 := by
  let c := weightComplement k hk
  have hfun : normalizationFactor k hk =
      auxiliaryFactor c * lambdaHalfDiscriminant ^ c.ell := by
    funext tau
    simp only [normalizationFactor, c, Pi.mul_apply, Pi.pow_apply]
  rw [hfun]
  exact analyticAt_cuspFunction_mul
    (analyticAt_cuspFunction_auxiliaryFactor c)
    (analyticAt_cuspFunction_pow analyticAt_cuspFunction_lambdaHalfDiscriminant c.ell)

/-- Scalar extension of the complete integral normalizing series is the actual width-two
q-expansion of the analytic normalizing factor. -/
theorem normalizationFactorSeries_map_eq_qExpansion (k : ℤ) (hk : Even k) :
    (normalizationFactorSeries k hk).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 (normalizationFactor k hk) := by
  let c := weightComplement k hk
  have hfun : normalizationFactor k hk =
      auxiliaryFactor c * lambdaHalfDiscriminant ^ c.ell := by
    funext tau
    simp only [normalizationFactor, c, Pi.mul_apply, Pi.pow_apply]
  rw [normalizationFactorSeries_map, auxiliaryFactorSeries_map_eq_qExpansion, hfun,
    UpperHalfPlane.qExpansion_mul (analyticAt_cuspFunction_auxiliaryFactor c)
      (analyticAt_cuspFunction_pow analyticAt_cuspFunction_lambdaHalfDiscriminant c.ell),
    UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_lambdaHalfDiscriminant]

/-- The selected expansion after weight normalization.  Its coefficient ring is still `ℤ`, so
normalization preserves integrality without introducing a denominator or a fractional shift. -/
def normalizedComponentSeries (k : ℤ) (hk : Even k) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  normalizationFactorSeries k hk * F

/-- Scalar extension of the normalized selected expansion separates into the integral auxiliary
series, the exact analytic ratio expansion, and the original selected expansion. -/
theorem normalizedComponentSeries_map (k : ℤ) (hk : Even k) (F : PowerSeries ℤ) :
    (normalizedComponentSeries k hk F).map (Int.castRingHom ℂ) =
      (auxiliaryFactorSeries (weightComplement k hk)).map (Int.castRingHom ℂ) *
        UpperHalfPlane.qExpansion 2 lambdaHalfDiscriminant ^ (weightComplement k hk).ell *
          F.map (Int.castRingHom ℂ) := by
  rw [normalizedComponentSeries, map_mul, normalizationFactorSeries_map]

private theorem order_e4IntegralSeries : e4IntegralSeries.order = 0 := by
  rw [PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero]
  simp [e4IntegralSeries, TauCeti.constantCoeff_divisorSumSeries]

private theorem order_e6IntegralSeries : e6IntegralSeries.order = 0 := by
  rw [PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero]
  simp [e6IntegralSeries, TauCeti.constantCoeff_divisorSumSeries]

private theorem order_discriminantWidthTwoSeries : discriminantWidthTwoSeries.order = 2 := by
  rw [discriminantWidthTwoSeries, PowerSeries.order_expand, PowerSeries.order_mul,
    PowerSeries.order_X, PowerSeries.order_pow]
  have hp : (PowerSeries.pentagonalSeries ℤ).order = 0 := by
    rw [PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero]
    simp
  rw [hp]
  norm_num

/-- If the numerator's leading `q` is divided by `Delta(tau)` instead of
`Delta(tau / 2)`, the width-two leading index is `1 - 2 = -1`.  This is the precise pole
avoided by the half-scaled denominator. -/
theorem fullDiscriminantRatio_leadingIndex :
    1 - ((discriminantWidthTwoSeries.order.toNat : ℕ) : ℤ) = -1 := by
  rw [order_discriminantWidthTwoSeries]
  norm_num

/-- The auxiliary series shifts the leading index by exactly twice the selected Delta exponent. -/
theorem order_auxiliaryFactorSeries {k : ℤ} (c : WeightComplement k) :
    (auxiliaryFactorSeries c).order = 2 * c.delta := by
  rw [auxiliaryFactorSeries, PowerSeries.order_mul, PowerSeries.order_mul,
    PowerSeries.order_pow, PowerSeries.order_pow, PowerSeries.order_pow,
    PowerSeries.order_expand, PowerSeries.order_expand, order_e4IntegralSeries,
    order_e6IntegralSeries, order_discriminantWidthTwoSeries]
  simp [nsmul_eq_mul, mul_comm]

/-- The analytic-unit part has order zero, so the complete factor has the same exact shift. -/
theorem order_normalizationFactorSeries (k : ℤ) (hk : Even k) :
    (normalizationFactorSeries k hk).order = 2 * (weightComplement k hk).delta := by
  rw [normalizationFactorSeries, PowerSeries.order_mul, order_auxiliaryFactorSeries,
    PowerSeries.order_pow]
  have hR : lambdaHalfDiscriminantSeries.order = 0 := by
    rw [PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero]
    simp [constantCoeff_lambdaHalfDiscriminantSeries]
  rw [hR]
  simp

/-- Integral Laurent expansion of a selected component after normalization. -/
def normalizedSelectedLaurentSeries (k : ℤ) (hk : Even k) (F : LaurentSeries ℤ) :
    LaurentSeries ℤ :=
  (normalizationFactorSeries k hk : LaurentSeries ℤ) * F

/-- An integral Laurent series for a selected component maps to the actual Laurent
q-expansion after normalization. -/
theorem normalizedSelectedLaurentSeries_map_eq_laurentQExpansion
    (k : ℤ) (hk : Even k) (f : ℍ → ℂ) (F : LaurentSeries ℤ)
    (hf : MeromorphicAt (UpperHalfPlane.cuspFunction 2 f) 0)
    (hF : HahnSeries.mapRingHom (Int.castRingHom ℂ) F =
      UpperHalfPlane.laurentQExpansion 2 f) :
    HahnSeries.mapRingHom (Int.castRingHom ℂ)
        (normalizedSelectedLaurentSeries k hk F) =
      UpperHalfPlane.laurentQExpansion 2 (normalizationFactor k hk * f) := by
  rw [normalizedSelectedLaurentSeries, map_mul, hF,
    HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
    normalizationFactorSeries_map_eq_qExpansion,
    ← UpperHalfPlane.laurentQExpansion_of_analyticAt
      (analyticAt_cuspFunction_normalizationFactor k hk),
    ← UpperHalfPlane.laurentQExpansion_mul
      (analyticAt_cuspFunction_normalizationFactor k hk).meromorphicAt hf]

/-- Complete finite convolution formula for every normalized Laurent coefficient. -/
theorem coeff_normalizedSelectedLaurentSeries (k : ℤ) (hk : Even k)
    (F : LaurentSeries ℤ) (n : ℤ) :
    (normalizedSelectedLaurentSeries k hk F).coeff n =
      ∑ ij ∈ Finset.antidiagonal
        (normalizationFactorSeries k hk : LaurentSeries ℤ).isPWO_support
        F.isPWO_support n,
        (normalizationFactorSeries k hk : LaurentSeries ℤ).coeff ij.1 * F.coeff ij.2 := by
  exact HahnSeries.coeff_mul

/-- A normalized selected Laurent expansion has only finitely many negative-power terms. -/
theorem normalizedSelectedLaurentSeries_finite_principal_part (k : ℤ) (hk : Even k)
    (F : LaurentSeries ℤ) :
    ∃ m : ℤ, ∀ n < m, (normalizedSelectedLaurentSeries k hk F).coeff n = 0 := by
  exact ⟨(normalizedSelectedLaurentSeries k hk F).order,
    fun _ hn ↦ HahnSeries.coeff_eq_zero_of_lt_order hn⟩

/-- For a nonzero selected component, normalization shifts its leading index by exactly
`2 * delta`; the unit `R ^ ell` contributes no shift. -/
theorem orderTop_normalizedSelectedLaurentSeries (k : ℤ) (hk : Even k)
    (F : LaurentSeries ℤ) :
    (normalizedSelectedLaurentSeries k hk F).orderTop =
      (2 * ((weightComplement k hk).delta : ℤ) : WithTop ℤ) + F.orderTop := by
  have hfactor : normalizationFactorSeries k hk ≠ 0 := by
    intro hzero
    have horder := order_normalizationFactorSeries k hk
    rw [hzero] at horder
    have hfinite : (2 * ((weightComplement k hk).delta : ℕ∞)) ≠ ⊤ := by
      simpa [Nat.cast_mul] using
        (ENat.natCast_ne_top (2 * (weightComplement k hk).delta))
    apply hfinite
    simpa using horder.symm
  rw [normalizedSelectedLaurentSeries, HahnSeries.orderTop_mul,
    PowerSeries.orderTop_coe_of_ne_zero hfactor, order_normalizationFactorSeries]
  simp

/-- For weight two the selected scalar is exactly `E4 E6 R`, with complementary weight ten. -/
theorem normalizationFactor_two (tau : ℍ) :
    normalizationFactor 2 (by norm_num) tau =
      _root_.ModularForm.E₄ tau * _root_.ModularForm.E₆ tau *
        lambdaHalfDiscriminant tau := by
  norm_num [normalizationFactor, auxiliaryFactor, weightComplement, complementE4Exponent,
    complementE6Exponent, complementDiscriminantExponent]

end TauCeti.ModularForm
