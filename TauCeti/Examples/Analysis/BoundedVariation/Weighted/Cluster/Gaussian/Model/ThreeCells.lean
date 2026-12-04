/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Checks: model interface areas for three cells at the origin

For `q = 3` the tangent space `simplexTangent (Fin 3)` is a plane, and for pairwise distinct
labels `i`, `j`, `k` the closed face `Σ^m_ij` of the model cluster with apex `0` is the ray from
the origin in the direction `−η_{ij,k} = (e_i + e_j − 2e_k)/√6`, the opposite of the conormal
`η_{ij,k}` (`TauCeti.modelInterfaceConormal i j k`). On a ray the one-dimensional Hausdorff
measure is arclength, and the Gaussian weight of the plane is `e^{−W(z)} = (2π)^{−1} e^{−‖z‖²/2}`,
so
`A^m_ij(0) = ∫_0^∞ (2π)^{−1} e^{−s²/2} ds = 1/(2√(2π))`, between `0.199471` and `0.199472`,
and the Gaussian perimeter of the model cluster is `P_γ(Ω^m) = 3/(2√(2π))`, between `0.598413`
and `0.598414`.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti
open scoped ENNReal Pointwise RealInnerProductSpace

namespace TauCeti.Examples.GaussianModelThreeCells

/-- For `q = 3` and pairwise distinct labels, the closed face `Σ^m_ij` is the ray
`{t • (−η_{ij,k}) | t ≥ 0}`. -/
theorem modelInterface_three_eq_image {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    modelInterface 3 i j = (fun t : ℝ => t • -modelInterfaceConormal i j k) '' Ici 0 := by
  have hl : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    intro l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hw (t : ℝ) (l : Fin 3) : (t • -modelInterfaceConormal i j k).val l =
      t * -((Real.sqrt 6)⁻¹ * (((if l = k then (1 : ℝ) else 0) - (if l = i then 1 else 0)) +
        ((if l = k then 1 else 0) - (if l = j then 1 else 0)))) := by
    simp only [Submodule.coe_smul, Submodule.coe_neg, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    rw [modelInterfaceConormal_apply]
  ext z
  simp only [mem_modelInterface, mem_image, mem_Ici]
  constructor
  · rintro ⟨hz, hle⟩
    have hs := mem_simplexTangent.1 z.property
    rw [Fin.sum_univ_three] at hs
    -- The third coordinate is `−2` times the common value of the first two.
    have hk : z.val k = -2 * z.val i := by
      rcases hl 0 with h0 | h0 | h0 <;> rcases hl 1 with h1 | h1 | h1 <;>
        rcases hl 2 with h2 | h2 | h2 <;> subst_vars <;> simp_all <;> linarith
    have hi : 0 ≤ z.val i := by linarith [hle k]
    refine ⟨Real.sqrt 6 * z.val i, by positivity, Subtype.ext (PiLp.ext fun l => ?_)⟩
    rw [hw]
    rcases hl l with rfl | rfl | rfl
    · simp [hij, hik]
      field_simp
    · simp [hij.symm, hjk, ← hz]
      field_simp
    · simp [hik.symm, hjk.symm, hk]
      field_simp
      ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨by rw [hw, hw]; simp [hij, hij.symm, hik, hjk], fun l => ?_⟩
    rw [hw, hw]
    rcases hl l with rfl | rfl | rfl
    · exact le_rfl
    · simp [hij, hij.symm, hik, hjk]
    · simp only [hik.symm, hjk.symm, hik, hij, ite_true, ite_false]
      have : 0 ≤ t * (Real.sqrt 6)⁻¹ := by positivity
      nlinarith

/-- `∫_0^∞ (2π)^{−1} e^{−s²/2} ds = 1/(2√(2π))`. -/
theorem integral_Ici_gaussian_two :
    ∫ s in Ici (0 : ℝ), (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * s ^ 2) =
      1 / (2 * Real.sqrt (2 * Real.pi)) := by
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_gaussian_Ioi]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt h2π.le
  have hs0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 h2π).ne'
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  field_simp
  rw [hs]

/-- **`A^m_ij(0) = 1/(2√(2π))` for `q = 3`.** -/
theorem modelInterfaceArea_three_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    modelInterfaceArea 3 i j 0 = ENNReal.ofReal (1 / (2 * Real.sqrt (2 * Real.pi))) := by
  set w : simplexTangent (Fin 3) := -modelInterfaceConormal i j k
  set f : ℝ → simplexTangent (Fin 3) := fun t => t • w
  have hw : ‖w‖ = 1 := by
    rw [norm_neg, ← Submodule.norm_coe, norm_modelInterfaceConormal hij hik hjk]
  have hf : Isometry f := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.dist_eq, Real.norm_eq_abs]
  have hme : MeasurableEmbedding f := hf.isClosedEmbedding.measurableEmbedding
  have hdim : Module.finrank ℝ (simplexTangent (Fin 3)) = 2 := by
    rw [finrank_simplexTangent, Fintype.card_fin]
  -- Arclength on the ray is Lebesgue measure on `[0, ∞)`.
  have hμ : (μH[1] : Measure (simplexTangent (Fin 3))).restrict (f '' Ici 0) =
      ((volume : Measure ℝ).restrict (Ici 0)).map f := by
    rw [← Measure.restrict_restrict_of_subset (image_subset_range f _),
      ← hf.map_hausdorffMeasure (Or.inl zero_le_one), hme.restrict_map,
      hme.injective.preimage_image, hausdorffMeasure_real]
  rw [modelInterfaceArea_def, zero_vadd, show (3 : ℕ) - 2 = 1 from rfl,
    Measure.euclideanHausdorffMeasure_one, modelInterface_three_eq_image hij hik hjk, hμ,
    hme.lintegral_map, ← integral_Ici_gaussian_two]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
    (.of_forall fun s => by positivity)]
  refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
  have hn : ‖f s‖ = |s| := by
    simp only [f, norm_smul, hw, mul_one, Real.norm_eq_abs]
  rw [exp_neg_gaussianWeight_of_norm_eq hn, hdim, sq_abs]
  congr 1
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  ring_nf

/-- `0.199471 < 1/(2√(2π)) < 0.199472`. -/
theorem one_div_two_mul_sqrt_two_pi_mem :
    1 / (2 * Real.sqrt (2 * Real.pi)) ∈ Ioo 0.199471 0.199472 := by
  have hlo : 2.506628 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d6]
  have hhi : Real.sqrt (2 * Real.pi) < 2.5066285 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d6]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- **The Gaussian perimeter of the model cluster with three cells** is
`P_γ(Ω^m) = 3/(2√(2π))`. -/
theorem modelCluster_three_perimeter :
    (modelCluster (q := 3) (by norm_num) 0).perimeter =
      ENNReal.ofReal (3 / (2 * Real.sqrt (2 * Real.pi))) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [modelCluster_perimeter le_rfl, Fin.sum_univ_three, h0, h1, h2,
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty, add_zero,
    modelInterfaceArea_three_zero (k := 2) (by decide) (by decide) (by decide),
    modelInterfaceArea_three_zero (k := 1) (by decide) (by decide) (by decide),
    modelInterfaceArea_three_zero (k := 0) (by decide) (by decide) (by decide),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- `0.598413 < 3/(2√(2π)) < 0.598414`, the decimal of the perimeter of the model cluster. -/
example : 3 / (2 * Real.sqrt (2 * Real.pi)) ∈ Ioo 0.598413 0.598414 := by
  have hlo : 2.506628 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d6]
  have hhi : Real.sqrt (2 * Real.pi) < 2.5066285 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d6]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

end TauCeti.Examples.GaussianModelThreeCells
