/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.ModularForms.Integral.ScalarDescent
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# Rational descent and integrality on the discriminant line

The first Fourier coefficient detects both the field of definition and membership in
the integral lattice of a multiple of `Δ`. We compare `√2 Δ` and `Δ / 11`.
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
  have h₁ : (qExpansion 1 Δ).coeff 1 = 1 := by
    rw [show ⇑Δ = _ from coe_discriminantNewform, ModularForm.discriminant_qExpansion_coeff_one]
  have hΔ : Δ ∈ diamondIntegral (Int.castRingHom ℂ).range 1 12 := by
    refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
    rw [Subsingleton.elim d 1, diamondOpCusp_one, LinearMap.id_apply,
      show ⇑Δ = _ from coe_discriminantNewform]
    obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n
    exact ⟨m, by rw [eq_intCast, hm]⟩
  have hK (L : IntermediateField ℚ ℂ) : Δ ∈ definedOver L 1 12 := by
    refine mem_definedOver_iff.mpr fun n ↦ ?_
    obtain ⟨m, hm⟩ := qExpansion_coeff_mem_of_mem_diamondIntegral hΔ n
    rw [← hm, eq_intCast]
    exact intCast_mem L m
  have hne : Δ ≠ 0 := fun h ↦ by simp [h, qExpansion_zero] at h₁
  have hq (c : ℂ) : (qExpansion 1 ⇑(c • Δ)).coeff 1 = c := by
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos
      (one_mem_strictPeriods_Gamma1_map 1),
      map_smul, CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul, h₁, mul_one]
  refine ⟨hq α, (smul_mem_definedOver_iff (hK K) hne).mpr
      (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)), ?_, hq _, ?_, ?_⟩
  · rw [smul_mem_definedOver_iff (hK ⊥) hne, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    refine irrational_sqrt_two ⟨q, ?_⟩
    simpa [α] using congrArg Complex.re hq
  · exact (smul_mem_definedOver_iff (hK ⊥) hne).mpr (by simp)
  · rw [smul_mem_diamondIntegral_iff_of_one_mem_span hΔ (Submodule.subset_span ⟨1, h₁⟩)]
    rintro ⟨m, hm⟩
    have h11 : ((m * 11 : ℤ) : ℂ) = 1 := by
      push_cast
      rw [eq_intCast] at hm
      rw [hm]
      norm_num
    have : m * 11 = 1 := by exact_mod_cast h11
    omega
