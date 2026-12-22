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

/-- For three cells, `DΨ(0) = −(3 A/√2) Id` with `A = 1/(2√(2π))`. -/
theorem hasFDerivAt_modelMeasureMap_three_zero :
    HasFDerivAt (modelMeasureMap 3)
      (-(3 * (1 / (2 * √(2 * Real.pi))) / √2) • (simplexTangent (Fin 3)).subtypeL) 0 := by
  refine (hasFDerivAt_modelMeasureMap (by norm_num) 0).congr_fderiv ?_
  set A := 1 / (2 * √(2 * Real.pi))
  ext w k
  have harea (j : Fin 3) : (modelInterfaceArea 3 k j 0).toReal * (w.val k - w.val j) =
      A * (w.val k - w.val j) := by
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · rw [GaussianModelThreeCells.modelInterfaceArea_three_zero hkj,
        ENNReal.toReal_ofReal (by positivity)]
  have hw := mem_simplexTangent.1 w.property
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, PiLp.smul_apply, smul_eq_mul]
  rw [interfaceOperator_apply_apply fun i j => by rw [modelInterfaceArea_comm],
    Finset.sum_congr rfl fun j _ => harea j, ← Finset.mul_sum, Finset.sum_sub_distrib, hw]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end TauCeti.Examples.GaussianModelMeasureMapThreeCells
