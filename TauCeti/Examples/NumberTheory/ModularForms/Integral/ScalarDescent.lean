/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.CharZero.RatCast
import TauCeti.NumberTheory.ModularForms.Integral.Rational
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# Rational descent and integrality on the discriminant line

The first Fourier coefficient shows that `√2 Δ` descends to `ℚ(√2)` and does not descend
to `ℚ`, while `Δ / 11` descends to `ℚ` and lies outside the integral diamond lattice. At
level 11 the same denominator obstructs integrality of the raised form.
-/

open UpperHalfPlane TauCeti TauCeti.CuspForm

example :
    let Δ := discriminantNewform.toCuspForm
    let α : ℂ := Real.sqrt 2
    let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    (qExpansion 1 ⇑(α • Δ)).coeff 1 = α ∧
      α • Δ ∈ definedOver K 1 12 ∧ α • Δ ∉ definedOver ⊥ 1 12 ∧
      (qExpansion 1 ⇑((11 : ℂ)⁻¹ • Δ)).coeff 1 = 11⁻¹ ∧
      (11 : ℂ)⁻¹ • Δ ∈ definedOver ⊥ 1 12 ∧
      (11 : ℂ)⁻¹ • Δ ∉ diamondIntegral (Int.castRingHom ℂ).range 1 12 := by
  intro Δ α K
  have h₁ : (qExpansion 1 Δ).coeff 1 = 1 := discriminantNewform.qExpansion_coeff_one
  have hΔ : Δ ∈ diamondIntegral (Int.castRingHom ℂ).range 1 12 := by
    refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
    dsimp only [Δ]
    rw [Subsingleton.elim d 1, diamondOpCusp_one, LinearMap.id_apply]
    simpa only [coe_discriminantNewform, Nat.cast_one] using
      TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem
        (N := 1) (R := (Int.castRingHom ℂ).range) n
  have hK (L : IntermediateField ℚ ℂ) : Δ ∈ definedOver L 1 12 :=
    mem_definedOver_iff_mem_diamondIntegral.mpr (diamondIntegral_mono bot_le hΔ)
  have hne : Δ ≠ 0 := discriminantNewform.toEigenformAwayFromLevel.ne_zero
  have hq (c : ℂ) : (qExpansion 1 ⇑(c • Δ)).coeff 1 = c := by
    rw [FunLike.coe_smul, _root_.ModularForm.qExpansion_smul one_pos
      (one_mem_strictPeriods_Gamma1_map 1), PowerSeries.coeff_smul, smul_eq_mul, h₁, mul_one]
  refine ⟨hq α, (smul_mem_definedOver_iff (hK K) hne).mpr
      (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)), ?_, hq _, ?_, ?_⟩
  · rw [smul_mem_definedOver_iff (hK ⊥) hne, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    refine irrational_sqrt_two ⟨q, ?_⟩
    simpa [α] using congrArg Complex.re hq
  · exact (smul_mem_definedOver_iff (hK ⊥) hne).mpr (by simp)
  · rw [smul_mem_diamondIntegral_iff_of_one_mem_span hΔ (Submodule.subset_span ⟨(1, 1), by simpa⟩)]
    simpa only [RingHom.mem_range, Set.mem_range, eq_intCast, Nat.cast_ofNat] using
      inv_natCast_notMem_intCast_range (K := ℂ) (n := 11) (by decide)

open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

/-- The rational form `Δ / 11` at level `11` has first coefficient `1 / 11`, so it is not in the
lattice: clearing only the primes away from the level `11` is not enough. Multiplying it by `11`
gives first coefficient `1` and a form of the lattice, as `Δ` has integer coefficients. -/
example :
    let h : 1 * 1 ∣ 11 := by decide
    let f := (11 : ℂ)⁻¹ • CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm
    (qExpansion 1 f).coeff 1 = 11⁻¹ ∧ f ∉ diamondIntegral (Int.castRingHom ℂ).range 11 12 ∧
      (qExpansion 1 ⇑((11 : ℂ) • f)).coeff 1 = 1 ∧
      (11 : ℂ) • f ∈ diamondIntegral (Int.castRingHom ℂ).range 11 12 := by
  intro h f
  have hq := _root_.ModularForm.qExpansion_smul (k := (12 : ℤ)) one_pos
    (one_mem_strictPeriods_Gamma1_map 11) (F := _root_.CuspForm ((Gamma1 11).map (mapGL ℝ)) 12)
  have h₁ : (qExpansion 1 f).coeff 1 = 11⁻¹ := by
    dsimp only [f]
    rw [FunLike.coe_smul, hq, PowerSeries.coeff_smul, smul_eq_mul,
      CuspForm.qExpansion_levelRaise_one, coe_discriminantNewform,
      ModularForm.discriminant_qExpansion_coeff_one, mul_one]
  have hV : (11 : ℂ) • f = CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm := by
    dsimp only [f]
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  refine ⟨h₁, fun hmem ↦ ?_, ?_, mem_diamondIntegral_iff.mpr fun d n ↦ ?_⟩
  · have hint := qExpansion_coeff_mem_of_mem_diamondIntegral hmem 1
    rw [h₁] at hint
    apply inv_natCast_notMem_intCast_range (K := ℂ) (n := 11) (by decide)
    simpa only [RingHom.mem_range, Set.mem_range, eq_intCast, Nat.cast_ofNat] using hint
  · rw [FunLike.coe_smul, hq, PowerSeries.coeff_smul, smul_eq_mul, h₁]
    norm_num
  · -- the diamond operators of level `11` act on `V₁ Δ` through the trivial group `(ℤ/1)ˣ`
    rw [hV, CuspForm.diamondOpCusp_levelRaise h, Subsingleton.elim (ZMod.unitsMap _ d) 1,
      diamondOpCusp_one, LinearMap.id_apply, CuspForm.qExpansion_levelRaise_one]
    simpa only [coe_discriminantNewform, Nat.cast_one] using
      TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem
        (N := 1) (R := (Int.castRingHom ℂ).range) n
