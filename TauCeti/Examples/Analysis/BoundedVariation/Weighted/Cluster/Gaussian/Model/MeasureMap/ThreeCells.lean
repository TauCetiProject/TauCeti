/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
import TauCeti.Examples.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.ThreeCells

/-!
# Checks: the derivative of the measure map for three cells at the origin

For `q = 3` and `x = 0` the three model interface areas are `A = 1/(2√(2π))`, so the interface
operator is `L_A = 3 A Id` on the tangent space, and the derivative of the measure map is
`DΨ(0) = −(3 A/√2) Id`, with `3 A/√2 = 0.423142…`.
-/

public section

noncomputable section

open TauCeti

namespace TauCeti.Examples.GaussianModelMeasureMapThreeCells

/-- For three cells, `L_{A^m(0)} = 3 A Id` on the tangent space, with `A = 1/(2√(2π))`. -/
theorem interfaceOperator_modelInterfaceArea_three_zero (w : simplexTangent (Fin 3)) :
    interfaceOperator 3 (fun i j => (modelInterfaceArea 3 i j 0).toReal) w =
      (3 * (1 / (2 * √(2 * Real.pi)))) • (w : EuclideanSpace ℝ (Fin 3)) := by
  set A := 1 / (2 * √(2 * Real.pi))
  ext k
  have harea (j : Fin 3) : (modelInterfaceArea 3 k j 0).toReal * (w.val k - w.val j) =
      A * (w.val k - w.val j) := by
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rw [GaussianModelThreeCells.modelInterfaceArea_three_zero hkj,
        ENNReal.toReal_ofReal (by positivity)]
  rw [interfaceOperator_apply_apply fun i j => by rw [modelInterfaceArea_comm],
    Finset.sum_congr rfl fun j _ => harea j, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mem_simplexTangent.1 w.property, PiLp.smul_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- For three cells, `DΨ(0) = −(3 A/√2) Id` with `A = 1/(2√(2π))`. -/
theorem hasFDerivAt_modelMeasureMap_three_zero :
    HasFDerivAt (modelMeasureMap 3)
      (-(3 * (1 / (2 * √(2 * Real.pi))) / √2) • (simplexTangent (Fin 3)).subtypeL) 0 := by
  refine (hasFDerivAt_modelMeasureMap 0).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  rw [interfaceOperator_modelInterfaceArea_three_zero, smul_smul]
  congr 1
  ring

end TauCeti.Examples.GaussianModelMeasureMapThreeCells
