/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Basic
public import Mathlib.Probability.CDF
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# The canonical Gaussian model cluster with two cells

For `q = 2` the tangent space `simplexTangent (Fin 2)` is the line through the unit vector
`u = (e_0 − e_1)/√2` (`TauCeti.modelInterfaceNormal 1 0`), and `⟪z, u⟫ = (z_0 − z_1)/√2`. This file
computes the model cluster explicitly, with `Φ = cdf (gaussianReal 0 1)` and
`φ = gaussianPDFReal 0 1`:

* the cell `t u + Ω^m_0` is the half-line `{z | t < ⟪z, u⟫}`
  (`TauCeti.translatedModelCell_two_smul_zero`);
* the measure map is `Ψ(t u) = (Φ(−t), Φ(t))` (`TauCeti.modelMeasureMap_two_smul_zero`,
  `TauCeti.modelMeasureMap_two_smul_one`);
* the closed face with apex `x` is the point `x`, and the zero-dimensional Hausdorff measure counts
  points, so the model interface area is `A^m_01(x) = φ(‖x‖)` (`TauCeti.modelInterfaceArea_two`),
  that is `A^m_01(t u) = φ(t)` (`TauCeti.modelInterfaceArea_two_smul`).

The derivative of `Ψ_0` along `u` is `−φ(t) = −A^m_01(t u)`
(`TauCeti.hasDerivAt_modelMeasureMap_two_smul_zero`).
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Pointwise RealInnerProductSpace

namespace TauCeti

/-- For two cells, every vector of the tangent space is a multiple of `u = (e_0 − e_1)/√2`. -/
theorem inner_smul_modelInterfaceNormal_one_zero (z : simplexTangent (Fin 2)) :
    ⟪z, modelInterfaceNormal 1 0⟫ • modelInterfaceNormal 1 0 = z := by
  have hs := mem_simplexTangent.1 z.property
  rw [Fin.sum_univ_two] at hs
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rw [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, inner_modelInterfaceNormal,
    modelInterfaceNormal_apply]
  fin_cases k
  · simp
    linear_combination (z.val 0 - z.val 1) * h2 - hs / 2
  · simp
    linear_combination (z.val 1 - z.val 0) * h2 - hs / 2

/-- For two cells, the inner product with the unit vector `u = (e_0 − e_1)/√2` is
`(z_0 − z_1)/√2`. -/
theorem inner_modelInterfaceNormal_one_zero (z : simplexTangent (Fin 2)) :
    ⟪z, modelInterfaceNormal 1 0⟫ = (z.val 0 - z.val 1) / √2 := by
  rw [inner_modelInterfaceNormal, inv_mul_eq_div]

/-- For two cells, the model cell `t u + Ω^m_0` is the half-line `{z | t < ⟪z, u⟫}`, the
preimage of `Ioi t` under `z ↦ ⟪z, u⟫`. -/
theorem translatedModelCell_two_smul_zero (t : ℝ) :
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
theorem modelMeasureMap_two_smul_zero (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 0 = cdf (gaussianReal 0 1) (-t) := by
  have hu : ‖(modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe]
    exact norm_modelInterfaceNormal (by decide)
  have hm : Measurable fun z : simplexTangent (Fin 2) => ⟪z, modelInterfaceNormal 1 0⟫ :=
    (continuous_id.inner continuous_const).measurable
  rw [modelMeasureMap_apply, translatedModelCell_two_smul_zero,
    ← Measure.map_apply hm measurableSet_Ioi, map_inner_stdGaussian_of_norm_eq_one hu,
    ← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
  simp

/-- `Ψ_1(t u) = Φ(t)`. -/
theorem modelMeasureMap_two_smul_one (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 1 = cdf (gaussianReal 0 1) t := by
  have h := sum_modelMeasureMap two_pos (t • modelInterfaceNormal (1 : Fin 2) 0)
  rw [Fin.sum_univ_two, modelMeasureMap_two_smul_zero, cdf_gaussianReal_zero_one_neg] at h
  linarith

/-- **The sign of the derivative.** Along `u`, `∂_u Ψ_0(t u) = −φ(t)`. -/
theorem hasDerivAt_modelMeasureMap_two_smul_zero (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-gaussianPDFReal 0 1 t) t := by
  simp only [modelMeasureMap_two_smul_zero]
  have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-t)).comp t (hasDerivAt_neg t)
  rwa [gaussianPDFReal_zero_neg, mul_neg_one] at h

/-- For two cells the closed face of the model cluster with apex `x` is the point `x`. -/
theorem vadd_modelInterface_two (x : simplexTangent (Fin 2)) :
    x +ᵥ modelInterface 2 0 1 = {x} := by
  ext z
  rw [mem_vadd_modelInterface, mem_modelInterface, mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    have hs := mem_simplexTangent.1 (z - x).property
    rw [Fin.sum_univ_two] at hs
    rw [← sub_eq_zero]
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Submodule.coe_zero, PiLp.zero_apply] <;>
      linarith
  · rintro rfl
    simp

/-- For two cells, the model interface area at `x` is `φ(‖x‖)`. -/
theorem modelInterfaceArea_two (x : simplexTangent (Fin 2)) :
    modelInterfaceArea 2 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 ‖x‖) := by
  have hdim : Module.finrank ℝ (simplexTangent (Fin 2)) = 1 := by
    rw [finrank_simplexTangent, Fintype.card_fin]
  rw [modelInterfaceArea_def, vadd_modelInterface_two, lintegral_singleton, Nat.sub_self,
    euclideanHausdorffMeasure_zero_apply, exp_neg_gaussianWeight_of_norm_eq rfl, hdim]
  simp [gaussianPDFReal_def, Real.sqrt_eq_rpow, Real.rpow_neg Real.two_pi_pos.le, neg_div]

/-- `A^m_01(t u) = φ(t)` along the unit vector `u = (e_0 − e_1)/√2`. -/
theorem modelInterfaceArea_two_smul (t : ℝ) :
    modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0) =
      ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  rw [modelInterfaceArea_two, norm_smul, ← Submodule.norm_coe,
    norm_modelInterfaceNormal (by decide), mul_one,
    Real.norm_eq_abs]
  rcases abs_choice t with h | h <;> simp [h, gaussianPDFReal_zero_neg]

end TauCeti
