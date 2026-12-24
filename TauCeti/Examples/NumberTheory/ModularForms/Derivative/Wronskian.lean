/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian.Cusp
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# A classical rank-two Serre Wronskian

The actual weight-12 family `(E₄³, Δ)` has changing-weight Serre Wronskian
`E₄² E₆ Δ`, a weight-26 form with a simple zero at the cusp.

## References

* T. Gannon, The theory of vector-valued modular forms for the modular group,
  arXiv:1310.4458v1, p. 7, equation (15) and Lemma 2.2(a).
-/

public noncomputable section

open UpperHalfPlane Derivative EisensteinSeries
open scoped ModularForm Manifold

namespace TauCeti

/-- The actual rank-two Serre Wronskian of `E₄³` and `Δ` in weight 12. -/
theorem modularWronskian_E₄_cube_discriminant :
    modularWronskian 12 ![(ModularForm.E₄ : ℍ → ℂ) ^ 3, ModularForm.discriminant] =
      (ModularForm.E₄ : ℍ → ℂ) ^ 2 * ModularForm.E₆ * ModularForm.discriminant := by
  ext z
  have hp := congrFun
    (normalizedDerivOfComplex_pow (ModularForm.E₄ : ℍ → ℂ) 3 ModularForm.E₄.holo') z
  simp only [Pi.mul_apply, Pi.pow_apply] at hp
  simp [modularWronskian_apply, Matrix.det_fin_two, serreDerivative_apply, hp,
    normalizedDerivOfComplex_E₄, ModularForm.normalizedDerivOfComplex_discriminant]
  ring

/-- The width-one native `q`-expansion of the actual rank-two Wronskian has order one. -/
theorem qExpansionOrderAtCusp_modularWronskian_E₄_cube_discriminant :
    qExpansionOrderAtCusp 1 (modularWronskian 12
      ![(ModularForm.E₄ : ℍ → ℂ) ^ 3, ModularForm.discriminant]) = 1 := by
  rw [qExpansionOrderAtCusp_def]
  have h4 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have h6 := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
  have hΔ : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using (ModularFormClass.analyticAt_cuspFunction_zero
      CuspForm.discriminant (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL)
  have h42 : AnalyticAt ℂ (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h4.continuousAt]
    exact h4.pow 2
  have h426 : AnalyticAt ℂ
      (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2 * ModularForm.E₆)) 0 := by
    rw [cuspFunction_mul h42.continuousAt h6.continuousAt]
    exact h42.mul h6
  have ho4 : (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by simp [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) (by norm_num)],
      by simp⟩
  have ho6 : (qExpansion 1 (ModularForm.E₆ : ℍ → ℂ)).order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by simp [E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) (by norm_num)],
      by simp⟩
  rw [modularWronskian_E₄_cube_discriminant, qExpansion_mul h426 hΔ,
    qExpansion_mul h42 h6, TauCeti.UpperHalfPlane.qExpansion_pow h4 2, PowerSeries.order_mul,
    PowerSeries.order_mul, PowerSeries.order_pow, ho4, ho6,
    ModularForm.discriminant_qExpansion_order]
  simp

end TauCeti
