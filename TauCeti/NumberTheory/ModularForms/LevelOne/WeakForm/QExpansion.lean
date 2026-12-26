/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent coefficients of level-one weak monomials

The Laurent expansion of `E₄ ^ A * E₆ ^ B * Δ ^ m` has coefficient one at `m`,
vanishes below `m`, and has integer coefficients. These facts determine the leading
terms of the bounded weak-form basis and the integrality of polynomial multiples of
the fixed-weight generator.
-/

public noncomputable section

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

open TauCeti.UpperHalfPlane

private theorem analyticAt_cuspFunction_E₄ :
    AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ zero_lt_one one_mem_strictPeriods_SL

private theorem analyticAt_cuspFunction_E₆ :
    AnalyticAt ℂ (cuspFunction 1 E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ zero_lt_one one_mem_strictPeriods_SL

private theorem meromorphicAt_cuspFunction_eisensteinProduct (A B : ℕ) :
    MeromorphicAt (cuspFunction 1 ((E₄ : ℍ → ℂ) ^ A * (E₆ : ℍ → ℂ) ^ B)) 0 :=
  meromorphicAt_cuspFunction_mul
    (meromorphicAt_cuspFunction_pow analyticAt_cuspFunction_E₄.meromorphicAt A)
    (meromorphicAt_cuspFunction_pow analyticAt_cuspFunction_E₆.meromorphicAt B)

/-- The standard level-one monomial is meromorphic at the cusp for every integer exponent of
the discriminant. -/
theorem meromorphicAt_cuspFunction_standardMonomial (A B : ℕ) (m : ℤ) :
    MeromorphicAt (cuspFunction 1 (fun τ ↦
      E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m)) 0 := by
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [Nat.cast_one] using analyticAt_cuspFunction_discriminant (N := 1)
  exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_eisensteinProduct A B)
    (meromorphicAt_cuspFunction_zpow hΔ.meromorphicAt m)

private theorem laurentQExpansion_standardMonomial (A B : ℕ) (m : ℤ) :
    laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m) =
      (laurentQExpansion 1 E₄) ^ A * (laurentQExpansion 1 E₆) ^ B *
        laurentQExpansion 1 (discriminant ^ m) := by
  rw [show (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m) =
      (E₄ : ℍ → ℂ) ^ A * (E₆ : ℍ → ℂ) ^ B * discriminant ^ m by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]]
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [Nat.cast_one] using analyticAt_cuspFunction_discriminant (N := 1)
  rw [laurentQExpansion_mul (meromorphicAt_cuspFunction_eisensteinProduct A B)
    (meromorphicAt_cuspFunction_zpow hΔ.meromorphicAt m)]
  rw [laurentQExpansion_mul
    (meromorphicAt_cuspFunction_pow analyticAt_cuspFunction_E₄.meromorphicAt A)
    (meromorphicAt_cuspFunction_pow analyticAt_cuspFunction_E₆.meromorphicAt B),
    laurentQExpansion_pow analyticAt_cuspFunction_E₄.meromorphicAt,
    laurentQExpansion_pow analyticAt_cuspFunction_E₆.meromorphicAt]

private theorem order_and_leadingCoeff_ofPowerSeries {p : PowerSeries ℂ}
    (hp : p.constantCoeff = 1) :
    ((HahnSeries.ofPowerSeries ℤ ℂ) p).order = 0 ∧
      ((HahnSeries.ofPowerSeries ℤ ℂ) p).leadingCoeff = 1 := by
  have hcoeff : ((HahnSeries.ofPowerSeries ℤ ℂ) p).coeff 0 = 1 := by
    simpa only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hp] using
      HahnSeries.ofPowerSeries_apply_coeff p 0
  have hporder : p.order = 0 := PowerSeries.order_eq_nat.mpr
    ⟨by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hp] using
      (one_ne_zero : (1 : ℂ) ≠ 0), fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  have hne := HahnSeries.ne_zero_of_coeff_ne_zero (hcoeff.trans_ne one_ne_zero)
  have horder : ((HahnSeries.ofPowerSeries ℤ ℂ) p).order = 0 := by
    apply WithTop.coe_inj.mp
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, PowerSeries.orderTop_coe, hporder]
    simp
  exact ⟨horder, by rw [HahnSeries.leadingCoeff_eq, horder, hcoeff]⟩

private theorem order_and_leadingCoeff_standardMonomial (A B : ℕ) (m : ℤ) :
    (laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m)).order = m ∧
      (laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m)).leadingCoeff =
        1 := by
  have h4 : (laurentQExpansion 1 E₄).order = 0 ∧
      (laurentQExpansion 1 E₄).leadingCoeff = 1 := by
    rw [laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₄]
    apply order_and_leadingCoeff_ofPowerSeries
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have h6 : (laurentQExpansion 1 E₆).order = 0 ∧
      (laurentQExpansion 1 E₆).leadingCoeff = 1 := by
    rw [laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₆]
    apply order_and_leadingCoeff_ofPowerSeries
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact E_qExpansion_coeff_zero _ ⟨3, rfl⟩
  have hDtop : (laurentQExpansion 1 discriminant).orderTop = (1 : ℤ) := by
    simpa using orderTop_laurentQExpansion_discriminant_pow (N := 1) 1
  have hDne := HahnSeries.orderTop_ne_top.mp (hDtop.trans_ne WithTop.coe_ne_top)
  have hD : (laurentQExpansion 1 discriminant).order = 1 :=
    WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hDne).trans hDtop)
  have hΔ : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 := by
    simpa only [Nat.cast_one] using analyticAt_cuspFunction_discriminant (N := 1)
  have hDlc : (laurentQExpansion 1 discriminant).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hD, laurentQExpansion_of_analyticAt hΔ]
    exact (HahnSeries.ofPowerSeries_apply_coeff _ 1).trans discriminant_qExpansion_coeff_one
  have h4ne := HahnSeries.leadingCoeff_ne_zero.mp (h4.2.trans_ne one_ne_zero)
  have h6ne := HahnSeries.leadingCoeff_ne_zero.mp (h6.2.trans_ne one_ne_zero)
  rw [laurentQExpansion_standardMonomial, laurentQExpansion_zpow hΔ.meromorphicAt]
  refine ⟨?_, ?_⟩
  · rw [HahnSeries.order_mul (mul_ne_zero (pow_ne_zero _ h4ne) (pow_ne_zero _ h6ne))
      (zpow_ne_zero _ hDne), HahnSeries.order_mul (pow_ne_zero _ h4ne) (pow_ne_zero _ h6ne),
      HahnSeries.order_pow, HahnSeries.order_pow, HahnSeries.order_zpow, h4.1, h6.1, hD]
    simp
  · rw [← HahnSeries.leadingCoeffHom_apply]
    simp only [map_mul, map_pow, map_zpow₀,
      HahnSeries.leadingCoeffHom_apply, h4.2, h6.2, hDlc, one_pow, one_zpow, mul_one]

/-- The leading Laurent coefficient of `E₄ ^ A * E₆ ^ B * Δ ^ m` is one. -/
theorem laurentQExpansion_standardMonomial_coeff_self (A B : ℕ) (m : ℤ) :
    (laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m)).coeff m = 1 := by
  obtain ⟨horder, hcoeff⟩ := order_and_leadingCoeff_standardMonomial A B m
  rwa [HahnSeries.leadingCoeff_eq, horder] at hcoeff

/-- Every Laurent coefficient of `E₄ ^ A * E₆ ^ B * Δ ^ m` below degree `m` vanishes. -/
theorem laurentQExpansion_standardMonomial_coeff_of_lt (A B : ℕ) (m : ℤ)
    {n : ℤ} (hn : n < m) :
    (laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m)).coeff n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rwa [(order_and_leadingCoeff_standardMonomial A B m).1]

/-- All Laurent coefficients of `E₄ ^ A * E₆ ^ B * Δ ^ m` are integers. -/
theorem laurentQExpansion_standardMonomial_mem_map_rangeS (A B : ℕ) (m : ℤ) :
    laurentQExpansion 1 (fun τ ↦ E₄ τ ^ A * E₆ τ ^ B * discriminant τ ^ m) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) : LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
  have h4 : laurentQExpansion 1 E₄ ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) : LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
    rw [laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₄, qExpansion_E₄_eq]
    exact ⟨(HahnSeries.ofPowerSeries ℤ ℤ) _,
      by rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]⟩
  have h6 : laurentQExpansion 1 E₆ ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) : LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
    rw [laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₆, qExpansion_E₆_eq]
    exact ⟨(HahnSeries.ofPowerSeries ℤ ℤ) _,
      by rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]⟩
  obtain ⟨Δm, hΔm⟩ := laurentQExpansion_discriminant_zpow_mem_range (N := 1) m
  rw [laurentQExpansion_standardMonomial]
  refine mul_mem (mul_mem (pow_mem h4 A) (pow_mem h6 B)) ⟨Δm, ?_⟩
  -- The function-space integer power is pointwise.
  have hpow : (fun τ : ℍ ↦ discriminant τ ^ m) = discriminant ^ m := (rfl)
  simpa only [Nat.cast_one, hpow] using hΔm

end TauCeti.ModularForm
