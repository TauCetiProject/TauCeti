/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order

/-!
# Checks for multiplication by the discriminant

The eta product `f = η(z) η(23z)` is a cusp form of weight one on `Γ₁(23)`. Its `q`-expansion is
`q ∏ₙ (1 - qⁿ)(1 - q²³ⁿ) = q - q² - q³ + ⋯`, the pentagonal series times its `q²³`-expansion.
Multiplying by `Δ = q - 24q² + 252q³ + ⋯` gives the form `f Δ = q² - 25q³ + ⋯` of weight `13`.
Multiplying back by `Δ⁻¹ = q⁻¹ (1 + 24q + ⋯)` recovers `a₁ = b₂ = 1` and
`a₂ = b₃ + 24 b₂ = -1` from the coefficients `bₙ` of `f Δ`: integral combinations, so the
denominator stays `1`. The pentagonal series and the integer-valued character also show that
every coefficient of every diamond translate of `f` is integral. At the level period `23`,
the diamond translate by `5` starts `-q²³ + q⁴⁶ + ⋯`. Since the width-one expansion of `f`
starts with coefficient `1`, it gives a nonzero element of the Deligne–Serre lattice in weight one.
-/

public section

open Complex Topology PowerSeries UpperHalfPlane ModularForm CongruenceSubgroup
open Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups Real

namespace TauCeti.Examples.EtaTwentyThree

/-- The exponents of `η(z) η(23z)` sum to twice the weight `1`. -/
theorem sum_exponents : ∑ δ ∈ Nat.divisors 23, (fun _ ↦ (1 : ℤ)) δ = 2 * 1 := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- The order condition at `∞`: `24 ∣ 1 + 23`. -/
theorem dvd_sum_divisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 23, (δ : ℤ) * (fun _ ↦ (1 : ℤ)) δ := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- The order condition at `0`: `24 ∣ 23 + 1`. -/
theorem dvd_sum_codivisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 23, ((23 / δ : ℕ) : ℤ) * (fun _ ↦ (1 : ℤ)) δ := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- `η(z) η(23z)` vanishes at every cusp. -/
theorem etaQuotientOrder_pos :
    ∀ d ∈ Nat.divisors 23, 0 < etaQuotientOrder 23 (fun _ ↦ 1) d := by
  simp only [(by decide : Nat.Prime 23).divisors, Finset.mem_insert, Finset.mem_singleton,
    etaQuotientOrder_def]
  rintro d (rfl | rfl) <;> norm_num [Finset.sum_pair]

/-- The eta product `η(z) η(23z)`, a cusp form of weight one on `Γ₁(23)`. -/
noncomputable def etaTwentyThree : CuspForm ((Gamma1 23).map (mapGL ℝ)) 1 :=
  etaQuotientCuspForm 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- `q E(q) E(q²³)`, with `E` the Euler function. -/
private noncomputable def etaTwentyThreeEuler : ℂ → ℂ :=
  (fun q ↦ q) * (eulerFunction * fun q : ℂ ↦ eulerFunction (q ^ 23))

private theorem analyticAt_etaTwentyThreeEuler : AnalyticAt ℂ etaTwentyThreeEuler 0 :=
  analyticAt_id.mul (analyticAt_eulerFunction_zero.mul (analyticAt_eulerFunction_comp_pow 23))

private theorem etaTwentyThree_eq_euler (τ : ℍ) :
    etaTwentyThree τ = etaTwentyThreeEuler (Function.Periodic.qParam 1 τ) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq₁ : Function.Periodic.qParam 1 (τ : ℂ) = cexp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  have hpow : cexp (2 * π * I * ((23 : ℕ) * τ)) = cexp (2 * π * I * τ) ^ 23 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hpre : cexp (2 * π * I * τ / 24) * cexp (2 * π * I * ((23 : ℕ) * τ) / 24) =
      cexp (2 * π * I * τ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [etaTwentyThree, coe_etaQuotientCuspForm]
  dsimp only
  rw [etaQuotient_apply, (by decide : Nat.Prime 23).divisors,
    Finset.prod_pair (by norm_num), eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod]
  simp only [etaTwentyThreeEuler, Pi.mul_apply, eulerFunction_eq_tprod hq,
    eulerFunction_eq_tprod (norm_pow_lt_one hq (by norm_num : 23 ≠ 0))]
  rw [hq₁, Nat.cast_one, one_mul, hpow, zpow_one, zpow_one, ← hpre]
  ring

private theorem cuspFunction_etaTwentyThree_eventuallyEq :
    cuspFunction 1 etaTwentyThree =ᶠ[𝓝 0] etaTwentyThreeEuler := by
  have heuler : ⇑etaTwentyThree = fun τ : ℍ ↦ etaTwentyThreeEuler (Function.Periodic.qParam 1 τ) :=
    funext etaTwentyThree_eq_euler
  rw [heuler]
  exact TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq one_pos
    analyticAt_etaTwentyThreeEuler.continuousAt

private theorem analyticAt_cuspFunction_etaTwentyThree :
    AnalyticAt ℂ (cuspFunction 1 etaTwentyThree) 0 :=
  analyticAt_etaTwentyThreeEuler.congr cuspFunction_etaTwentyThree_eventuallyEq.symm

/-- The `q`-expansion of `η(z) η(23z)` is `q P(q) P(q²³)`, with `P` the pentagonal series. -/
theorem qExpansion_etaTwentyThree :
    qExpansion 1 etaTwentyThree =
      X * (pentagonalSeries ℂ * expand 23 (by norm_num) (pentagonalSeries ℂ)) := by
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries analyticAt_cuspFunction_etaTwentyThree,
    taylorSeries_congr cuspFunction_etaTwentyThree_eventuallyEq, etaTwentyThreeEuler,
    taylorSeries_mul analyticAt_id (analyticAt_eulerFunction_zero.mul
      (analyticAt_eulerFunction_comp_pow 23)),
    taylorSeries_mul analyticAt_eulerFunction_zero (analyticAt_eulerFunction_comp_pow 23),
    taylorSeries_id, taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow]

/-- `η(z) η(23z) = q - q² - q³ + ⋯`. -/
theorem qExpansion_etaTwentyThree_coeff :
    (qExpansion 1 etaTwentyThree).coeff 0 = 0 ∧ (qExpansion 1 etaTwentyThree).coeff 1 = 1 ∧
      (qExpansion 1 etaTwentyThree).coeff 2 = -1 ∧ (qExpansion 1 etaTwentyThree).coeff 3 = -1 := by
  have h2 : coeff 2 (pentagonalSeries ℂ) = -1 := by
    simpa [(by norm_num [pentagonal_def] : pentagonal (-1) = 2)] using
      coeff_pentagonalSeries_pentagonal ℂ (-1)
  simp [qExpansion_etaTwentyThree, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_expand,
    coeff_X, h2]

/-- `f Δ`, a modular form of weight `13` on `Γ₁(23)`. -/
noncomputable abbrev etaTwentyThreeMulDiscriminant : ModularForm ((Gamma1 23).map (mapGL ℝ)) 13 :=
  mulDiscriminant (Subgroup.map_le_range _ _) (CuspForm.toModularFormₗ etaTwentyThree)

/-- The `q`-expansion of `f Δ` is the product of those of `f` and `Δ`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant :
    qExpansion 1 etaTwentyThreeMulDiscriminant =
      qExpansion 1 etaTwentyThree * qExpansion 1 discriminant := by
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
  have hcoe : ⇑(CuspForm.toModularFormₗ etaTwentyThree) = ⇑etaTwentyThree :=
    funext (CuspForm.toModularFormₗ_apply _)
  rw [coe_mulDiscriminant, hcoe]
  exact qExpansion_mul analyticAt_cuspFunction_etaTwentyThree hΔ

/-- `f Δ = q² - 25q³ + ⋯`. -/
theorem qExpansion_etaTwentyThreeMulDiscriminant_coeff :
    (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 1 = 0 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 = 1 ∧
      (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 = -25 := by
  obtain ⟨h0, h1, h2, h3⟩ := qExpansion_etaTwentyThree_coeff
  rw [qExpansion_etaTwentyThreeMulDiscriminant]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3,
    discriminant_qExpansion_coeff_zero, discriminant_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_two]
  norm_num

/-- Multiplying `f Δ = b₂ q² + b₃ q³ + ⋯` by `Δ⁻¹ = q⁻¹ (1 + 24q + ⋯)` recovers
`(a₁, a₂) = (b₂, b₃ + 24 b₂) = (1, -1)`, with denominator `1`. -/
example :
    (qExpansion 1 etaTwentyThree).coeff 1 = (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 ∧
      (qExpansion 1 etaTwentyThree).coeff 2 =
        (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 3 +
          24 * (qExpansion 1 etaTwentyThreeMulDiscriminant).coeff 2 := by
  obtain ⟨-, h1, h2, -⟩ := qExpansion_etaTwentyThree_coeff
  obtain ⟨-, h2', h3'⟩ := qExpansion_etaTwentyThreeMulDiscriminant_coeff
  rw [h1, h2, h2', h3']
  norm_num

/-- Every diamond translate of `η(z) η(23z)` has integral coefficients at infinity. -/
theorem etaTwentyThree_mem_diamondIntegral :
    etaTwentyThree ∈ CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1 := by
  have hf := etaQuotientCuspForm_mem_cuspFormCharSpace 23 (fun _ ↦ 1) 1 sum_exponents
    dvd_sum_divisor_mul_exponents dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos
  refine CuspForm.mem_diamondIntegral_of_mem_cuspFormCharSpace
    (f := etaTwentyThree) hf ?_ ?_
  · exact etaQuotientChar_mem _ _ _ _
  · intro n
    let P := pentagonalSeries ℤ
    refine RingHom.mem_range.mpr ⟨coeff n (X * (P * expand 23 (by decide) P)), ?_⟩
    rw [← coeff_map, qExpansion_etaTwentyThree]
    simp only [P, map_mul, map_X, map_expand, map_pentagonalSeries]

/-- At period `23`, the diamond translate by `5` starts `-q²³ + q⁴⁶ + ⋯`.
The level period places the coefficients at multiples of `23`, and the character
value `χ(5) = -1` reverses their signs. -/
example :
    let g := diamondOpCusp 1 (ZMod.unitOfCoprime 5 (by decide)) etaTwentyThree
    let F := qExpansion 23 g
    F.coeff 1 = 0 ∧ F.coeff 23 = -1 ∧ F.coeff 46 = 1 := by
  let u : (ZMod 23)ˣ := ZMod.unitOfCoprime 5 (by decide)
  let χ := etaQuotientChar 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents
  have hχ : etaTwentyThree ∈ cuspFormCharSpace 1 χ :=
    etaQuotientCuspForm_mem_cuspFormCharSpace 23 _ 1 _ _ _ _
  have hu : (χ u : ℂ) = -1 := by
    rw [etaQuotientChar_apply _ _ _ u (d := 5) (by simp [u]),
      (by decide : Nat.Prime 23).divisors, Finset.prod_pair (by norm_num)]
    simp only [Nat.cast_one, Nat.cast_ofNat, zpow_one]
    rw [kroneckerSym_of_odd (-1) (by decide), kroneckerSym_of_odd 1 (by decide),
      kroneckerSym_of_odd 23 (by decide)]
    norm_num
  have hp := one_mem_strictPeriods_Gamma1_map 23
  have h23 : (23 : ℝ) ∈ ((Gamma1 23).map (mapGL ℝ)).strictPeriods := by
    simpa using nsmul_mem hp 23
  have hexp : qExpansion 23 etaTwentyThree =
      expand 23 (by decide) (qExpansion 1 etaTwentyThree) := by
    simpa using qExpansion_nat_mul (h := 1) one_ne_zero (by decide : 0 < 23)
      (SlashInvariantFormClass.periodic_comp_ofComplex etaTwentyThree hp)
      (ModularFormClass.analyticAt_cuspFunction_zero etaTwentyThree one_pos hp)
  dsimp only
  rw [CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace hχ u (by norm_num) h23,
    hu, hexp]
  obtain ⟨_, h1, h2, _⟩ := qExpansion_etaTwentyThree_coeff
  norm_num [coeff_smul, coeff_expand, h1, h2]

/-- In contrast to level one, the weight-one Deligne–Serre lattice has positive rank at
level `23`. The first coefficient witnesses nonvanishing. -/
example : 0 < Module.finrank ℤ (CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1) := by
  let f : CuspForm.diamondIntegral (Int.castRingHom ℂ).range 23 1 :=
    ⟨etaTwentyThree, etaTwentyThree_mem_diamondIntegral⟩
  have hf : f ≠ 0 := by
    intro h
    have he : etaTwentyThree = 0 := congrArg Subtype.val h
    have h₁ := qExpansion_etaTwentyThree_coeff.2.1
    rw [he, ← CuspForm.qExpansionCoeffₗ_apply one_pos
      (one_mem_strictPeriods_Gamma1_map 23), map_zero] at h₁
    exact zero_ne_one h₁
  have := nontrivial_of_ne f 0 hf
  exact Module.finrank_pos

end TauCeti.Examples.EtaTwentyThree
