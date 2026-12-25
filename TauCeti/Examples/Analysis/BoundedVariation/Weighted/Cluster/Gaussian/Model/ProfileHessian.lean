/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Profile.Hessian
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellMeasure
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Examples.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.ThreeCells

/-!
# Checks: the gradient and the Hessian of the Gaussian model profile

* **Two cells.** Let `u = (e_0 − e_1)/√2` and `x = t u`, so that `Ψ(x) = (Φ(−t), Φ(t))`. The
  derivative of `I_m` along `u` is `t/√2` (`fderiv_modelProfile_two`), which is `I'(v_0)/√2` with
  `I' = −Φ⁻¹`, and the second derivative along `u` is `−1/(2 φ(t))`
  (`fderiv_fderiv_modelProfile_two`), which is `I''(v_0)/2` with `I'' = −1/I`.
* **Three cells at the symmetric point.** `Ψ(0) = (1/3, 1/3, 1/3)` (`modelMeasureMap_zero_apply`).
  There the gradient of `I_m` vanishes (`fderiv_modelProfile_zero`), and the Hessian is
  `−(3A)⁻¹ Id` with `A = 1/(2√(2π))` (`fderiv_fderiv_modelProfile_three_zero`), where
  `(3A)⁻¹ = 1.67108…` (`inv_three_mul_area_mem`).
-/

public section

noncomputable section

open ProbabilityTheory Set TauCeti
open scoped RealInnerProductSpace

namespace TauCeti.Examples.GaussianModelProfileHessian

/-- The unit vector `u = (e_0 − e_1)/√2` has `⟪u, u⟫ = 1`. -/
private theorem inner_modelInterfaceNormal_self_two :
    innerSL ℝ (modelInterfaceNormal 1 0 : simplexTangent (Fin 2)) (modelInterfaceNormal 1 0) =
      1 := by
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, ← Submodule.norm_coe,
    norm_modelInterfaceNormal one_ne_zero, one_pow]

/-- For two cells, `∂_u I_m(Ψ(t u)) = t/√2`. -/
theorem fderiv_modelProfile_two (t : ℝ) :
    fderiv ℝ (fun w : simplexTangent (Fin 2) =>
        modelProfile 2 (modelMeasureMap 2 (t • modelInterfaceNormal 1 0) + w)) 0
      (modelInterfaceNormal 1 0) = t / √2 := by
  rw [(hasFDerivAt_modelProfile _).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul,
    inner_modelInterfaceNormal_self_two, smul_eq_mul]
  ring

/-- For two cells, `L_{A^m(t u)} u = 2 φ(t) u`. -/
theorem modelInterfaceOperatorEquiv_two (t : ℝ) :
    modelInterfaceOperatorEquiv (t • modelInterfaceNormal (1 : Fin 2) 0)
        (modelInterfaceNormal 1 0) =
      (2 * gaussianPDFReal 0 1 t) • modelInterfaceNormal 1 0 := by
  have hs := mem_simplexTangent.1 (modelInterfaceNormal (1 : Fin 2) 0).property
  rw [Fin.sum_univ_two] at hs
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rw [coe_modelInterfaceOperatorEquiv_apply,
    interfaceOperator_apply_apply fun i j => by rw [modelInterfaceArea_comm], Submodule.coe_smul,
    PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  have hA : (modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0)).toReal =
      gaussianPDFReal 0 1 t := by
    rw [modelInterfaceArea_two_smul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  match k with
  | 0 =>
    rw [hA]
    linear_combination (-gaussianPDFReal 0 1 t) * hs
  | 1 =>
    rw [modelInterfaceArea_comm 2 1 0, hA]
    linear_combination (-gaussianPDFReal 0 1 t) * hs

/-- For two cells, `∂_u² I_m(Ψ(t u)) = −1/(2 φ(t))`. -/
theorem fderiv_fderiv_modelProfile_two (t : ℝ) :
    fderiv ℝ (fderiv ℝ fun w : simplexTangent (Fin 2) =>
        modelProfile 2 (modelMeasureMap 2 (t • modelInterfaceNormal 1 0) + w)) 0
      (modelInterfaceNormal 1 0) (modelInterfaceNormal 1 0) = -1 / (2 * gaussianPDFReal 0 1 t) := by
  have hφ := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have h : (modelInterfaceOperatorEquiv (t • modelInterfaceNormal (1 : Fin 2) 0)).symm
      (modelInterfaceNormal 1 0) = (2 * gaussianPDFReal 0 1 t)⁻¹ • modelInterfaceNormal 1 0 := by
    rw [ContinuousLinearEquiv.symm_apply_eq, map_smul, modelInterfaceOperatorEquiv_two, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hφ), one_smul]
  rw [(hasFDerivAt_fderiv_modelProfile _).fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h,
    map_smul, FunLike.coe_smul, Pi.smul_apply, inner_modelInterfaceNormal_self_two, smul_eq_mul]
  ring

/-- The symmetric point: `Ψ(0) = (1/q, …, 1/q)`. -/
theorem modelMeasureMap_zero_apply {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    modelMeasureMap q 0 i = 1 / q := by
  rw [modelMeasureMap_apply, translatedModelCell_zero, ← withDensity_exp_neg_gaussianWeight,
    ← weightedMeasure_def, weightedMeasure_modelCell hq]
  simp

/-- The gradient of the model profile vanishes at the symmetric point `Ψ(0)`. -/
theorem fderiv_modelProfile_zero (q : ℕ) :
    fderiv ℝ (fun w : simplexTangent (Fin q) =>
      modelProfile q (modelMeasureMap q 0 + w)) 0 = 0 := by
  rw [(hasFDerivAt_modelProfile 0).fderiv, map_zero, smul_zero]

/-- For three cells, `L_{A^m(0)} = 3A Id` with `A = 1/(2√(2π))`. -/
theorem modelInterfaceOperatorEquiv_three_zero (w : simplexTangent (Fin 3)) :
    modelInterfaceOperatorEquiv 0 w = (3 * (1 / (2 * √(2 * Real.pi)))) • w := by
  set A := 1 / (2 * √(2 * Real.pi))
  refine Subtype.ext (PiLp.ext fun k => ?_)
  have harea (j : Fin 3) : (modelInterfaceArea 3 k j 0).toReal * (w.val k - w.val j) =
      A * (w.val k - w.val j) := by
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rw [GaussianModelThreeCells.modelInterfaceArea_three_zero hkj,
        ENNReal.toReal_ofReal (by positivity)]
  rw [coe_modelInterfaceOperatorEquiv_apply,
    interfaceOperator_apply_apply fun i j => by rw [modelInterfaceArea_comm],
    Finset.sum_congr rfl fun j _ => harea j, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mem_simplexTangent.1 w.property, Submodule.coe_smul, PiLp.smul_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- For three cells, the Hessian of the model profile at `(1/3, 1/3, 1/3)` is `−(3A)⁻¹ Id` with
`A = 1/(2√(2π))`. -/
theorem fderiv_fderiv_modelProfile_three_zero (a c : simplexTangent (Fin 3)) :
    fderiv ℝ (fderiv ℝ fun w : simplexTangent (Fin 3) =>
        modelProfile 3 (modelMeasureMap 3 0 + w)) 0 a c =
      -(3 * (1 / (2 * √(2 * Real.pi))))⁻¹ * ⟪a, c⟫ := by
  have hA : 3 * (1 / (2 * √(2 * Real.pi))) ≠ 0 := by positivity
  have h : (modelInterfaceOperatorEquiv (0 : simplexTangent (Fin 3))).symm a =
      (3 * (1 / (2 * √(2 * Real.pi))))⁻¹ • a := by
    rw [ContinuousLinearEquiv.symm_apply_eq, modelInterfaceOperatorEquiv_three_zero,
      smul_inv_smul₀ hA]
  rw [(hasFDerivAt_fderiv_modelProfile _).fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, neg_mul, innerSL_apply_apply]

/-- `(3A)⁻¹ = 1.67108…` for `A = 1/(2√(2π))`. -/
theorem inv_three_mul_area_mem :
    (3 * (1 / (2 * √(2 * Real.pi))))⁻¹ ∈ Ioo 1.67107 1.67109 := by
  obtain ⟨hlo, hhi⟩ := GaussianModelThreeCells.one_div_two_mul_sqrt_two_pi_mem
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    norm_num at hhi ⊢
    linarith
  · rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    norm_num at hlo ⊢
    linarith

end TauCeti.Examples.GaussianModelProfileHessian
