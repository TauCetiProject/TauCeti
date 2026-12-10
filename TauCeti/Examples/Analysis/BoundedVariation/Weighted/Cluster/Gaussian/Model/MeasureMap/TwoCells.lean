/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap
public import TauCeti.Examples.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
public import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Checks: the measure map for two cells

For `q = 2` the tangent space `simplexTangent (Fin 2)` is the line through the unit vector
`u = (e_0 − e_1)/√2` (`TauCeti.modelInterfaceNormal 1 0`), and `⟪z, u⟫ = (z_0 − z_1)/√2`. For
`x = t u` the model cell `x + Ω^m_0` is the half-line `{z | ⟪z, u⟫ > t}`, so the measure map is
`Ψ(t u) = (Φ(−t), Φ(t))`, `Φ = cdf (gaussianReal 0 1)`. Its derivative along `u` is
`∂_u Ψ_0(t u) = −φ(t)`, which is `−A^m_01(t u)` (the model interface area of
`TauCeti.Examples.GaussianModelArea.modelInterfaceArea_two_smul`): the derivative formula
`∂_w Ψ_i(x) = Σ_{j ≠ i} ⟨w, n_ij⟩ A^m_ij(x)` with `n_01 = −u`. The opposite sign would give
`+φ(t)`.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.Examples.GaussianModelMeasureMapTwoCells

/-- For two cells, the inner product with the unit vector `u = (e_0 − e_1)/√2` is
`(z_0 − z_1)/√2`. -/
theorem inner_modelInterfaceNormal_one_zero (z : simplexTangent (Fin 2)) :
    ⟪z, modelInterfaceNormal 1 0⟫ = (z.val 0 - z.val 1) / √2 := by
  rw [inner_modelInterfaceNormal, inv_mul_eq_div]

/-- For two cells, the model cell `t u + Ω^m_0` is the half-line `{z | t < ⟪z, u⟫}`, the
preimage of `Ioi t` under `z ↦ ⟪z, u⟫`. -/
theorem translatedModelCell_smul_zero (t : ℝ) :
    translatedModelCell (t • modelInterfaceNormal (1 : Fin 2) 0) 0 =
      (fun z => ⟪z, modelInterfaceNormal 1 0⟫) ⁻¹' Ioi t := by
  have h2 : (0 : ℝ) < √2 := by positivity
  ext z
  simp only [translatedModelCell_eq_iInter, mem_iInter, Subtype.forall, Fin.forall_fin_two,
    ne_eq, not_true_eq_false, IsEmpty.forall_iff, one_ne_zero, not_false_eq_true,
    forall_const, true_and, mem_ofPred_eq, mem_preimage, mem_Ioi, inner_modelCellNormal,
    inner_modelInterfaceNormal_one_zero, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul,
    modelInterfaceNormal_apply, Fin.isValue, zero_ne_one, ite_true, ite_false]
  have hu : t * ((√2)⁻¹ * (0 - 1)) - t * ((√2)⁻¹ * (1 - 0)) = -(t * √2) := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [hu, lt_div_iff₀ h2]
  constructor <;> intro h <;> linarith

/-- `Ψ_0(t u) = Φ(−t)`. -/
theorem modelMeasureMap_smul_zero (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 0 = cdf (gaussianReal 0 1) (-t) := by
  have hu : ‖(modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe]
    exact norm_modelInterfaceNormal (by decide)
  have hm : Measurable fun z : simplexTangent (Fin 2) => ⟪z, modelInterfaceNormal 1 0⟫ :=
    (continuous_id.inner continuous_const).measurable
  rw [modelMeasureMap_apply, translatedModelCell_smul_zero,
    ← Measure.map_apply hm measurableSet_Ioi, map_inner_stdGaussian_of_norm_eq_one hu,
    ← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
  simp

/-- `Ψ_1(t u) = Φ(t)`. -/
theorem modelMeasureMap_smul_one (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 1 = cdf (gaussianReal 0 1) t := by
  have h := sum_modelMeasureMap two_pos (t • modelInterfaceNormal (1 : Fin 2) 0)
  rw [Fin.sum_univ_two, modelMeasureMap_smul_zero, cdf_gaussianReal_zero_one_neg] at h
  linarith

/-- **The sign of the derivative.** Along `u`, `∂_u Ψ_0(t u) = −φ(t)`. -/
theorem hasDerivAt_modelMeasureMap_smul_zero (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-gaussianPDFReal 0 1 t) t := by
  simp only [modelMeasureMap_smul_zero]
  have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-t)).comp t (hasDerivAt_neg t)
  rwa [gaussianPDFReal_zero_neg, mul_neg_one] at h

/-- The derivative `∂_u Ψ_0(t u)` is `−A^m_01(t u)`, minus the model interface area. -/
example (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-(modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0)).toReal) t := by
  rw [GaussianModelArea.modelInterfaceArea_two_smul,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]
  exact hasDerivAt_modelMeasureMap_smul_zero t

end TauCeti.Examples.GaussianModelMeasureMapTwoCells
