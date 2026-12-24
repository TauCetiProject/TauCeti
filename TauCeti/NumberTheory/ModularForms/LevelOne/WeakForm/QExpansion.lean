/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic

/-!
# Laurent expansions of standard level-one monomials

This file gives the Laurent expansion of `E₄ ^ A * E₆ ^ B * Δ ^ m`, its leading coefficient,
its vanishing below the leading exponent, and its integral coefficient range.
-/

public noncomputable section

open Polynomial UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

private noncomputable def deltaInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ Classical.choose (exists_discriminant_qExpansion_coeff_eq_intCast n)

private theorem map_deltaInt :
    PowerSeries.map (Int.castRingHom ℂ) deltaInt = qExpansion 1 discriminant := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [deltaInt, PowerSeries.coeff_mk]
  exact (Classical.choose_spec (exists_discriminant_qExpansion_coeff_eq_intCast n)).symm

private noncomputable def deltaTailInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ deltaInt.coeff (n + 1)

private theorem deltaInt_eq_X_mul_deltaTailInt :
    deltaInt = PowerSeries.X * deltaTailInt := by
  rw [PowerSeries.eq_X_mul_shift_add_const deltaInt]
  simp only [deltaTailInt]
  have hzero : deltaInt.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [deltaInt, PowerSeries.coeff_mk]
    exact_mod_cast (Classical.choose_spec
      (exists_discriminant_qExpansion_coeff_eq_intCast 0)).symm.trans
        discriminant_qExpansion_coeff_zero
  rw [hzero]
  simp

private theorem deltaTailInt_constantCoeff : deltaTailInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [deltaTailInt, PowerSeries.coeff_mk]
  simp only [deltaInt, PowerSeries.coeff_mk]
  exact_mod_cast (Classical.choose_spec
    (exists_discriminant_qExpansion_coeff_eq_intCast 1)).symm.trans
      discriminant_qExpansion_coeff_one

private theorem isUnit_deltaTailInt : IsUnit deltaTailInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, deltaTailInt_constantCoeff]
  exact isUnit_one

private noncomputable def eFourInt : PowerSeries ℤ :=
  1 + 240 * TauCeti.divisorSumSeries 3

private noncomputable def eSixInt : PowerSeries ℤ :=
  1 - 504 * TauCeti.divisorSumSeries 5

private theorem eFourInt_constantCoeff : eFourInt.constantCoeff = 1 := by
  simp [eFourInt]

private theorem eSixInt_constantCoeff : eSixInt.constantCoeff = 1 := by
  simp [eSixInt]

private theorem isUnit_eFourInt : IsUnit eFourInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, eFourInt_constantCoeff]
  exact isUnit_one

private theorem isUnit_eSixInt : IsUnit eSixInt := by
  rw [PowerSeries.isUnit_iff_constantCoeff, eSixInt_constantCoeff]
  exact isUnit_one

private noncomputable def standardPowerSeriesUnitInt (A B : ℕ) (m : ℤ) :
    (PowerSeries ℤ)ˣ :=
  isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B * isUnit_deltaTailInt.unit ^ m

private theorem constantCoeff_val_zpow_deltaTailUnit (m : ℤ) :
    (↑(isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ).constantCoeff = 1 := by
  let F : (PowerSeries ℤ)ˣ →* ℤˣ :=
    Units.map PowerSeries.constantCoeff.toMonoidHom
  have hu : F isUnit_deltaTailInt.unit = 1 := by
    apply Units.ext
    change deltaTailInt.constantCoeff = 1
    exact deltaTailInt_constantCoeff
  change (↑(F (isUnit_deltaTailInt.unit ^ m)) : ℤ) = 1
  rw [map_zpow, hu, one_zpow]
  rfl

private theorem standardPowerSeriesUnitInt_constantCoeff (A B : ℕ) (m : ℤ) :
    (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ).constantCoeff = 1 := by
  change PowerSeries.constantCoeff
    (↑(isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B *
      isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ) = 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    map_mul, map_pow, isUnit_eFourInt.unit_spec, isUnit_eSixInt.unit_spec,
    eFourInt_constantCoeff, eSixInt_constantCoeff, constantCoeff_val_zpow_deltaTailUnit,
    one_pow, one_mul]

private theorem map_unit_zpow (F : PowerSeries ℤ →+* LaurentSeries ℂ)
    (u : (PowerSeries ℤ)ˣ) (m : ℤ) :
    F ↑(u ^ m) = (F ↑u) ^ m := by
  calc
    F ↑(u ^ m) = ↑(Units.map F.toMonoidHom (u ^ m)) := rfl
    _ = ↑((Units.map F.toMonoidHom u) ^ m) := by rw [map_zpow]
    _ = (F ↑u) ^ m := Units.val_zpow_eq_zpow_val _ _

private theorem laurentQExpansion_standardMonomial (A B : ℕ) (m : ℤ) :
    UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m) =
      HahnSeries.single m 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ)
          (PowerSeries.map (Int.castRingHom ℂ)
            (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ)) := by
  have hE4an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6an := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos
    one_mem_strictPeriods_SL
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  change UpperHalfPlane.laurentQExpansion 1
      (((fun tau ↦ E₄ tau) ^ A) * ((fun tau ↦ E₆ tau) ^ B) *
        ((fun tau ↦ discriminant tau) ^ m)) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
    (f := (fun tau ↦ E₄ tau) ^ A * (fun tau ↦ E₆ tau) ^ B)
    (g := (fun tau ↦ discriminant tau) ^ m)
    (UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE4an.meromorphicAt A)
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE6an.meromorphicAt B))
    (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hDan.meromorphicAt m)]
  rw [UpperHalfPlane.laurentQExpansion_mul
    (f := (fun tau ↦ E₄ tau) ^ A) (g := (fun tau ↦ E₆ tau) ^ B)
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE4an.meromorphicAt A)
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow hE6an.meromorphicAt B)]
  rw [UpperHalfPlane.laurentQExpansion_pow (f := fun tau ↦ E₄ tau) hE4an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_pow (f := fun tau ↦ E₆ tau) hE6an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_zpow (f := fun tau ↦ discriminant tau)
      hDan.meromorphicAt]
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hE4an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hE6an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt
      (f := fun tau ↦ discriminant tau) hDan]
  rw [qExpansion_E₄_eq, qExpansion_E₆_eq, ← map_deltaInt,
    deltaInt_eq_X_mul_deltaTailInt]
  simp only [map_mul, PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
  rw [mul_zpow, ← LaurentSeries.val_unitX,
    ← Units.val_zpow_eq_zpow_val, LaurentSeries.val_unitX_zpow]
  change _ = HahnSeries.single m 1 * (HahnSeries.ofPowerSeries ℤ ℂ)
    (PowerSeries.map (Int.castRingHom ℂ)
      (↑(isUnit_eFourInt.unit ^ A * isUnit_eSixInt.unit ^ B *
        isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ))
  have hdelta :
      (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.map (Int.castRingHom ℂ)
        (↑(isUnit_deltaTailInt.unit ^ m) : PowerSeries ℤ)) =
        ((HahnSeries.ofPowerSeries ℤ ℂ)
          (PowerSeries.map (Int.castRingHom ℂ) deltaTailInt)) ^ m := by
    simpa only [RingHom.comp_apply, isUnit_deltaTailInt.unit_spec] using
      map_unit_zpow ((HahnSeries.ofPowerSeries ℤ ℂ).comp
        (PowerSeries.map (Int.castRingHom ℂ))) isUnit_deltaTailInt.unit m
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [isUnit_eFourInt.unit_spec, isUnit_eSixInt.unit_spec, hdelta]
  simp only [eFourInt, eSixInt]
  ring

/-- The leading Laurent coefficient of `E₄ ^ A * E₆ ^ B * Δ ^ m` is one. -/
theorem laurentQExpansion_standardMonomial_coeff_self (A B : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m)).coeff m = 1 := by
  rw [laurentQExpansion_standardMonomial, HahnSeries.coeff_single_mul]
  simp only [sub_self, one_mul]
  calc
    _ = (PowerSeries.map (Int.castRingHom ℂ)
          (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ)).coeff 0 :=
      HahnSeries.ofPowerSeries_apply_coeff _ 0
    _ = 1 := by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        standardPowerSeriesUnitInt_constantCoeff]
      simp

/-- Every Laurent coefficient of `E₄ ^ A * E₆ ^ B * Δ ^ m` below degree `m` vanishes. -/
theorem laurentQExpansion_standardMonomial_coeff_of_lt (A B : ℕ) (m : ℤ)
    {n : ℤ} (hn : n < m) :
    (UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m)).coeff n = 0 := by
  rw [laurentQExpansion_standardMonomial, HahnSeries.coeff_single_mul]
  rw [one_mul]
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨a, ha⟩
  simp only [Nat.castOrderEmbedding_apply] at ha
  omega

/-- All Laurent coefficients of `E₄ ^ A * E₆ ^ B * Δ ^ m` are integers. -/
theorem laurentQExpansion_standardMonomial_mem_int (A B : ℕ) (m : ℤ) :
    UpperHalfPlane.laurentQExpansion 1 (fun tau ↦
      E₄ tau ^ A * E₆ tau ^ B * discriminant tau ^ m) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
  rw [laurentQExpansion_standardMonomial]
  refine ⟨HahnSeries.single m 1 * (HahnSeries.ofPowerSeries ℤ ℤ)
    (↑(standardPowerSeriesUnitInt A B m) : PowerSeries ℤ), ?_⟩
  simp only [map_mul, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
  have hsingle : (HahnSeries.single m (1 : ℤ)).map (Int.castRingHom ℂ) =
      HahnSeries.single m (1 : ℂ) := by
    ext n
    by_cases h : n = m <;> simp [h]
  rw [hsingle]

/-- The cusp function of `Δ ^ N` has meromorphic order exactly `N` at zero. -/
theorem meromorphicOrderAt_cuspFunction_discriminant_pow (N : ℕ) :
    meromorphicOrderAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 = (N : ℤ) := by
  have hDan := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hpowmer : MeromorphicAt (cuspFunction 1 (fun tau ↦ discriminant tau ^ N)) 0 := by
    exact UpperHalfPlane.meromorphicAt_cuspFunction_pow hDan.meromorphicAt N
  have hpowfun : (fun tau ↦ discriminant tau ^ N) = discriminant ^ N := rfl
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hpowmer]
  rw [hpowfun]
  simpa using (orderTop_laurentQExpansion_discriminant_pow (N := 1) N)

end TauCeti.ModularForm
