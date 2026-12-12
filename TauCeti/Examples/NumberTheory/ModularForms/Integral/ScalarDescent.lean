/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Integral.Rational
public import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.CharZero.RatCast
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar

/-!
# Rational descent and integrality on the discriminant line

All Fourier coefficients of `Δ` are integral, so scaling by `√2` gives a form over `ℚ(√2)`
and scaling by `1/11` gives a form over `ℚ`. The first coefficients show that `√2 Δ` does not
descend to `ℚ` and `Δ / 11` lies outside the integral lattice. The same denominator obstructs
integrality after raising the level to 11.
-/

open UpperHalfPlane TauCeti TauCeti.CuspForm

private theorem discriminantNewform_mem_diamondIntegral :
    discriminantNewform.toCuspForm ∈ diamondIntegral (Int.castRingHom ℂ).range 1 12 := by
  refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
  rw [Subsingleton.elim d 1, diamondOpCusp_one, LinearMap.id_apply]
  simpa only [coe_discriminantNewform, Nat.cast_one] using
    TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem
      (N := 1) (R := (Int.castRingHom ℂ).range) n

/-- Multiplying the discriminant by `√2` requires a quadratic coefficient field,
while dividing by `11` preserves rationality but loses integrality. -/
public theorem TauCeti.Examples.discriminantNewform_scalarDescent :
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
  have hΔ : Δ ∈ diamondIntegral (Int.castRingHom ℂ).range 1 12 :=
    discriminantNewform_mem_diamondIntegral
  have hK (L : IntermediateField ℚ ℂ) : Δ ∈ definedOver L 1 12 := by
    refine mem_definedOver_iff_mem_diamondIntegral.mpr (diamondIntegral_mono ?_ hΔ)
    intro x hx
    obtain ⟨m, rfl⟩ := RingHom.mem_range.mp hx
    rw [eq_intCast]
    exact intCast_mem _ m
  have hne : Δ ≠ 0 := discriminantNewform.toEigenformAwayFromLevel.ne_zero
  have hq (c : ℂ) : (qExpansion 1 ⇑(c • Δ)).coeff 1 = c := by
    rw [FunLike.coe_smul, TauCeti.CuspForm.qExpansion_one_coeff_smul_Gamma1_map, h₁, mul_one]
  refine ⟨hq α, (smul_mem_definedOver_iff (hK K) hne).mpr
      (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)), ?_, hq _, ?_, ?_⟩
  · rw [smul_mem_definedOver_iff (hK ⊥) hne, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    refine irrational_sqrt_two ⟨q, ?_⟩
    simpa [α] using congrArg Complex.re hq
  · exact (smul_mem_definedOver_iff (hK ⊥) hne).mpr (by simp)
  · rw [smul_mem_diamondIntegral_iff_of_one_mem_span hΔ (Submodule.subset_span ⟨(1, 1), by simpa⟩)]
    exact (inv_natCast_mem_intCast_range_iff (K := ℂ) 11).not.mpr (by decide)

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
  have h₁ : (qExpansion 1 f).coeff 1 = 11⁻¹ := by
    dsimp only [f]
    rw [FunLike.coe_smul, TauCeti.CuspForm.qExpansion_one_coeff_smul_Gamma1_map,
      CuspForm.qExpansion_levelRaise_one,
      discriminantNewform.qExpansion_coeff_one, mul_one]
  have hV : (11 : ℂ) • f = CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm := by
    exact smul_inv_smul₀ (by norm_num : (11 : ℂ) ≠ 0) _
  refine ⟨h₁, fun hmem ↦ ?_, ?_, mem_diamondIntegral_iff.mpr fun d n ↦ ?_⟩
  · have hint := qExpansion_coeff_mem_of_mem_diamondIntegral hmem 1
    rw [h₁] at hint
    exact (inv_natCast_mem_intCast_range_iff (K := ℂ) 11).not.mpr (by decide) hint
  · rw [hV, CuspForm.qExpansion_levelRaise_one, discriminantNewform.qExpansion_coeff_one]
  · rw [hV, CuspForm.diamondOpCusp_levelRaise h, CuspForm.qExpansion_levelRaise_one]
    exact mem_diamondIntegral_iff.mp discriminantNewform_mem_diamondIntegral _ n
