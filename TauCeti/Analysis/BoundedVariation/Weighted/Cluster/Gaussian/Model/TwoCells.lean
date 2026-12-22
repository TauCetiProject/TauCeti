/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Basic
public import Mathlib.Probability.CDF
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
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
  (`TauCeti.translatedModelCell_two_smul_zero_eq_preimage_Ioi`);
* the measure map is `Ψ(t u) = (Φ(−t), Φ(t))` (`TauCeti.modelMeasureMap_two_smul_apply_zero`,
  `TauCeti.modelMeasureMap_two_smul_apply_one`);
* the closed face with apex `x` is the point `x`, and the zero-dimensional Hausdorff measure counts
  points, so the model interface area is `A^m_01(x) = φ(‖x‖)` (`TauCeti.modelInterfaceArea_two`),
  that is `A^m_01(t u) = φ(t)` (`TauCeti.modelInterfaceArea_two_smul`).

The derivative of `Ψ_0` along `u` is `−φ(t) = −A^m_01(t u)`
(`TauCeti.hasDerivAt_modelMeasureMap_two_smul_apply_zero`).

The case `q = 2` is the one that the results of `Model/Area.lean` on the reduced-boundary interfaces
leave out, since they need a tangent space of dimension at least `2`. Combining the two gives, for
every `q ≥ 2`, that the model interface areas of distinct labels are finite
(`TauCeti.modelInterfaceArea_ne_top`) and that the total Gaussian perimeter is
`P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)` (`TauCeti.modelCluster_perimeter`).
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
  match k with
  | 0 =>
    rw [ite_eq_right zero_ne_one, ite_eq_left rfl]
    linear_combination (z.val 0 - z.val 1) * h2 - hs / 2
  | 1 =>
    rw [ite_eq_left rfl, ite_eq_right one_ne_zero]
    linear_combination (z.val 1 - z.val 0) * h2 - hs / 2

/-- For two cells, the inner product with the unit vector `u = (e_0 − e_1)/√2` is
`(z_0 − z_1)/√2`. -/
theorem inner_modelInterfaceNormal_one_zero (z : simplexTangent (Fin 2)) :
    ⟪z, modelInterfaceNormal 1 0⟫ = (z.val 0 - z.val 1) / √2 := by
  rw [inner_modelInterfaceNormal, inv_mul_eq_div]

/-- For two cells, the model cell `t u + Ω^m_0` is the half-line `{z | t < ⟪z, u⟫}`, the
preimage of `Ioi t` under `z ↦ ⟪z, u⟫`. -/
theorem translatedModelCell_two_smul_zero_eq_preimage_Ioi (t : ℝ) :
    translatedModelCell (t • modelInterfaceNormal (1 : Fin 2) 0) 0 =
      (fun z => ⟪z, modelInterfaceNormal 1 0⟫) ⁻¹' Ioi t := by
  have h2 : (0 : ℝ) < √2 := by positivity
  ext z
  rw [mem_translatedModelCell, mem_modelCell, mem_preimage, mem_Ioi,
    inner_modelInterfaceNormal_one_zero, lt_div_iff₀ h2]
  have hu0 : (t • modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2)).val 0 =
      t * (√2)⁻¹ := by simp [modelInterfaceNormal_apply]
  have hu1 : (t • modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2)).val 1 =
      -(t * (√2)⁻¹) := by simp [modelInterfaceNormal_apply]
  have key : t * (√2)⁻¹ * 2 = t * √2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  simp only [Fin.forall_fin_two, ne_eq, not_true_eq_false, false_implies, one_ne_zero,
    not_false_eq_true, true_implies, true_and, Submodule.coe_sub, PiLp.sub_apply, hu0, hu1]
  constructor <;> intro h <;> linarith

/-- `Ψ_0(t u) = Φ(−t)`. -/
theorem modelMeasureMap_two_smul_apply_zero (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 0 = cdf (gaussianReal 0 1) (-t) := by
  have hu : ‖(modelInterfaceNormal (1 : Fin 2) 0 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe]
    exact norm_modelInterfaceNormal (by decide)
  have hm : Measurable fun z : simplexTangent (Fin 2) => ⟪z, modelInterfaceNormal 1 0⟫ :=
    (continuous_id.inner continuous_const).measurable
  rw [modelMeasureMap_apply, translatedModelCell_two_smul_zero_eq_preimage_Ioi,
    ← Measure.map_apply hm measurableSet_Ioi, map_inner_stdGaussian_of_norm_eq_one hu,
    ← measureReal_def, measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
  simp

/-- `Ψ_1(t u) = Φ(t)`. -/
theorem modelMeasureMap_two_smul_apply_one (t : ℝ) :
    modelMeasureMap 2 (t • modelInterfaceNormal 1 0) 1 = cdf (gaussianReal 0 1) t := by
  have h := sum_modelMeasureMap two_pos (t • modelInterfaceNormal (1 : Fin 2) 0)
  rw [Fin.sum_univ_two, modelMeasureMap_two_smul_apply_zero, cdf_gaussianReal_zero_one_neg] at h
  linarith

/-- **The sign of the derivative.** Along `u`, `∂_u Ψ_0(t u) = −φ(t)`. -/
theorem hasDerivAt_modelMeasureMap_two_smul_apply_zero (t : ℝ) :
    HasDerivAt (fun s => modelMeasureMap 2 (s • modelInterfaceNormal 1 0) 0)
      (-gaussianPDFReal 0 1 t) t := by
  simp only [modelMeasureMap_two_smul_apply_zero]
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

/-- The total Gaussian perimeter of the model cluster with two cells is its interface area. -/
theorem modelCluster_two_perimeter (x : simplexTangent (Fin 2)) :
    (modelCluster le_rfl x).perimeter = modelInterfaceArea 2 0 1 x := by
  rw [← inner_smul_modelInterfaceNormal_one_zero x]
  set t := ⟪x, modelInterfaceNormal 1 0⟫
  have hn : ‖(modelInterfaceNormal 0 1 : simplexTangent (Fin 2))‖ = 1 := by
    rw [← Submodule.norm_coe, norm_modelInterfaceNormal zero_ne_one]
  have hcell : translatedModelCell (t • modelInterfaceNormal (1 : Fin 2) 0) 0 =
      {z | ⟪z, modelInterfaceNormal 0 1⟫ < -t} := by
    rw [translatedModelCell_two_smul_zero_eq_preimage_Ioi]
    ext z
    rw [mem_preimage, mem_Ioi, mem_ofPred_eq, ← neg_modelInterfaceNormal 1 0,
      inner_neg_right z (modelInterfaceNormal 1 0), neg_lt_neg_iff]
  rw [Cluster.perimeter_eq_weightedPerimeter_cell_zero contDiff_gaussianWeight,
    ← gaussianPerimeter_def, modelCluster_cell, hcell, gaussianPerimeter_setOf_inner_lt hn,
    gaussianPDFReal_zero_neg, modelInterfaceArea_two_smul]

/-! ### Perimeter and finite areas for at least two cells

For `3 ≤ q` the model interface areas are the interface areas of the model cluster, which determine
its perimeter. The tangent space of dimension one, for `q = 2`, is covered by the computations
above. -/

/-- For distinct labels, the model interface area is finite. -/
theorem modelInterfaceArea_ne_top {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : modelInterfaceArea q i j x ≠ ∞ := by
  have hq : 2 ≤ q := by
    have := Fin.val_ne_of_ne hij
    omega
  obtain rfl | hq := hq.eq_or_lt
  · have h : modelInterfaceArea 2 0 1 x ≠ ∞ := by
      rw [modelInterfaceArea_two]
      exact ENNReal.ofReal_ne_top
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => exact h
    | 1, 0 => rwa [modelInterfaceArea_comm]
    | 1, 1 => exact absurd rfl hij
  · have hn : 2 ≤ Module.finrank ℝ (simplexTangent (Fin q)) :=
      two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
    rw [← modelCluster_interfaceArea hq x hij]
    exact (modelCluster (Nat.le_of_succ_le hq) x).interfaceArea_ne_top contDiff_gaussianWeight
      hn hij

/-- For distinct labels, the model interface area is a positive real number. -/
theorem toReal_modelInterfaceArea_pos {q : ℕ} (x : simplexTangent (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : 0 < (modelInterfaceArea q i j x).toReal :=
  ENNReal.toReal_pos (modelInterfaceArea_pos x hij).ne' (modelInterfaceArea_ne_top x hij)

/-- **The total Gaussian perimeter of the model cluster** is the sum of its model interface
areas: `P_γ(x + Ω^m) = Σ_{i<j} A^m_ij(x)`. -/
theorem modelCluster_perimeter {q : ℕ} (hq : 2 ≤ q) (x : simplexTangent (Fin q)) :
    (modelCluster hq x).perimeter = ∑ i, ∑ j ∈ Finset.Ioi i, modelInterfaceArea q i j x := by
  obtain rfl | hq3 := hq.eq_or_lt
  · have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [modelCluster_two_perimeter, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
      Finset.sum_empty, add_zero]
  · have hn : 2 ≤ Module.finrank ℝ (simplexTangent (Fin q)) :=
      two_le_finrank_simplexTangent (by rwa [Fintype.card_fin])
    rw [Cluster.perimeter_eq_sum_interfaceArea contDiff_gaussianWeight hn]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      modelCluster_interfaceArea hq3 x (Finset.mem_Ioi.1 hj).ne

end TauCeti
