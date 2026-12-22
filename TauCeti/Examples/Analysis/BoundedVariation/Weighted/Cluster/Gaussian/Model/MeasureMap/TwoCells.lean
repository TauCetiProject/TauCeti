/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.TwoCells

/-!
# Checks: the sign of the derivative of the measure map for two cells

For `q = 2` and the unit vector `u = (e_0 − e_1)/√2` the measure map is `Ψ(t u) = (Φ(−t), Φ(t))`, so
`∂_u Ψ_0(t u) = −φ(t)`. The general formula `∂_w Ψ_i(x) = Σ_j ⟨w, n_ij⟩ A^m_ij(x)` gives
`⟨u, n_01⟩ A^m_01(t u) = −A^m_01(t u)`, because `n_01 = −u`, and `A^m_01(t u) = φ(t)`. The opposite
sign would give `+φ(t)`.
-/

public section

noncomputable section

open ProbabilityTheory TauCeti
open scoped RealInnerProductSpace

namespace TauCeti.Examples.GaussianModelMeasureMapTwoCells

/-- The derivative `∂_u Ψ_0(t u)` is `−A^m_01(t u)`, minus the model interface area. -/
example (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-(modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0)).toReal) t := by
  rw [modelInterfaceArea_two_smul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  exact hasDerivAt_modelMeasureMap_two_smul_apply_zero t

/-- The general formula for the derivative along `u` gives the same value. -/
example (t : ℝ) :
    ∑ j, ⟪(modelInterfaceNormal 1 0 : simplexTangent (Fin 2)), modelInterfaceNormal 0 j⟫ *
        (modelInterfaceArea 2 0 j (t • modelInterfaceNormal 1 0)).toReal =
      -gaussianPDFReal 0 1 t := by
  have h : ⟪(modelInterfaceNormal 1 0 : simplexTangent (Fin 2)), modelInterfaceNormal 0 1⟫ =
      -1 := by
    rw [← neg_modelInterfaceNormal, inner_neg_left, real_inner_self_eq_norm_sq,
      ← Submodule.norm_coe, norm_modelInterfaceNormal zero_ne_one, one_pow]
  rw [Fin.sum_univ_two, modelInterfaceNormal_self, inner_zero_right, h,
    modelInterfaceArea_two_smul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  ring

end TauCeti.Examples.GaussianModelMeasureMapTwoCells
