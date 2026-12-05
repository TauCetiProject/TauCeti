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
`TauCeti.Examples.GaussianModelArea.modelInterfaceArea_two`): the derivative formula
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
  rw [Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [modelInterfaceNormal_apply, RCLike.inner_apply, conj_trivial]
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
  ring

/-- For two cells, the model cell `t u + Ω^m_0` is the half-line `{z | t < ⟪z, u⟫}`. -/
theorem translatedModelCell_smul_zero (t : ℝ) :
    translatedModelCell (t • modelInterfaceNormal (1 : Fin 2) 0) 0 =
      {z | t < ⟪z, modelInterfaceNormal 1 0⟫} := by
  have h2 : (0 : ℝ) < √2 := by positivity
  ext z
  simp only [mem_translatedModelCell, mem_modelCell, mem_ofPred_eq,
    inner_modelInterfaceNormal_one_zero]
  have hall : (∀ j : Fin 2, j ≠ 0 → (z - t • modelInterfaceNormal 1 0).val j <
      (z - t • modelInterfaceNormal 1 0).val 0) ↔
      (z - t • modelInterfaceNormal 1 0).val 1 < (z - t • modelInterfaceNormal 1 0).val 0 :=
    ⟨fun h => h 1 one_ne_zero, fun h j hj => by
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      exact h⟩
  rw [hall]
  simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, modelInterfaceNormal_apply]
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false]
  have key : (√2)⁻¹ = √2 / 2 := by rw [inv_eq_iff_eq_inv, inv_div, Real.div_sqrt]
  rw [lt_div_iff₀ h2, key]
  constructor <;> intro h <;> linarith

/-- `Ψ_0(t u) = Φ(−t)`. -/
theorem modelMeasureMap_smul_zero (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 0 = cdf (gaussianReal 0 1) (-t) := by
  have hu : ‖(modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe]
    exact norm_modelInterfaceNormal (by decide)
  have hmap := map_inner_stdGaussian_of_norm_eq_one hu
  have hm : Measurable fun z : simplexTangent (Fin 2) => ⟪z, modelInterfaceNormal 1 0⟫ :=
    (continuous_id.inner continuous_const).measurable
  rw [modelMeasureMap_apply, translatedModelCell_smul_zero,
    show {z : simplexTangent (Fin 2) | t < ⟪z, modelInterfaceNormal 1 0⟫} =
      (fun z => ⟪z, modelInterfaceNormal 1 0⟫) ⁻¹' Ioi t from rfl,
    ← Measure.map_apply hm measurableSet_Ioi, hmap, ← measureReal_def,
    measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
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
  simpa [Function.comp_def, gaussianPDFReal_def] using h

/-- The derivative `∂_u Ψ_0(t u)` is `−A^m_01(t u)`, minus the model interface area. -/
example (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-(modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0)).toReal) t := by
  have hu : ‖(t • modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2))‖ = |t| := by
    rw [norm_smul, ← Submodule.norm_coe, norm_modelInterfaceNormal (by decide), mul_one,
      Real.norm_eq_abs]
  rw [GaussianModelArea.modelInterfaceArea_two, hu,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)]
  simpa [gaussianPDFReal_def, sq_abs] using hasDerivAt_modelMeasureMap_smul_zero t

end TauCeti.Examples.GaussianModelMeasureMapTwoCells
