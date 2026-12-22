/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Simplicial
public import Mathlib.Probability.CDF
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellMeasure
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Basic
import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
import TauCeti.Examples.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.ThreeCells
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Checks: simplicial clusters on the standard basis and on two points

The standard basis vectors `e_0, …, e_{q−1}` of `EuclideanSpace ℝ (Fin q)` are at common distance
`√2` from each other. For them the embedding `ι(z) = (√2 / √2) Σ_k z_k e_k` of
`TauCeti.simplicialEmbedding` is the inclusion of the sum-zero hyperplane, and the apex
`TauCeti.simplicialApex` is `0`, because all the centres have norm `1`. So the strict Voronoi cell
of `e_i` is the set of points whose orthogonal projection onto the sum-zero hyperplane lies in the
canonical model cell `Ω^m_i`, the cone of points whose `i`-th coordinate is strictly largest. Each
cell has Gaussian measure `1/q`, and for `q = 3` the total Gaussian perimeter of the cluster in
`EuclideanSpace ℝ (Fin 3)` is `3/(2√(2π))`, that of the model cluster of the plane
`simplexTangent (Fin 3)`.

For two points `p_0 ≠ p_1` of any space the cell of `p_0` is the half-space `{y | ⟪y, ν⟫ < s}` with
`ν = (p_1 − p_0)/d` and `s = (‖p_1‖² − ‖p_0‖²)/(2d)`, so its measure is `Φ(s)` and the total
perimeter is `φ(s)`, computed here from the half-space without the model cluster.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Examples.GaussianModelSimplicial

variable {q : ℕ}

/-- For the standard basis the embedding `ι` is the inclusion of the sum-zero hyperplane. -/
theorem simplicialEmbedding_single (z : simplexTangent (Fin q)) :
    simplicialEmbedding (fun k => EuclideanSpace.single k (1 : ℝ)) √2 z = z := by
  rw [simplicialEmbedding_apply, div_self (Real.sqrt_ne_zero'.2 zero_lt_two), one_smul]
  ext k
  simp [Pi.single_apply]

/-- For the standard basis the apex is `0`: all the centres have norm `1`. -/
theorem simplicialApex_single :
    simplicialApex (fun k : Fin q => EuclideanSpace.single k (1 : ℝ)) √2 = 0 := by
  apply Subtype.ext
  ext k
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos k).ne'
  simp [simplicialApex_apply]
  field_simp
  ring

/-- The strict Voronoi cell of `e_i` is the preimage of the model cell `Ω^m_i` under the adjoint of
the inclusion of the sum-zero hyperplane. -/
example (i : Fin q) :
    strictVoronoiCell (fun k => EuclideanSpace.single k (1 : ℝ)) i =
      LinearMap.adjoint (simplicialEmbedding (fun k => EuclideanSpace.single k (1 : ℝ)) √2) ⁻¹'
        modelCell q i := by
  rw [strictVoronoiCell_eq_preimage_translatedModelCell (Real.sqrt_pos.2 zero_lt_two),
    simplicialApex_single, translatedModelCell_zero]

/-- Distinct standard basis vectors are at distance `√2`. -/
theorem norm_single_sub_single {i j : Fin q} (hij : i ≠ j) :
    ‖(EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin q))‖ =
      √2 := by
  rw [← coe_modelCellNormal, Submodule.norm_coe, norm_modelCellNormal hij.symm]

/-- **The cells of the standard basis have Gaussian measure `1/q`.** -/
theorem stdGaussian_strictVoronoiCell_single (hq : 2 ≤ q) (i : Fin q) :
    stdGaussian (EuclideanSpace ℝ (Fin q))
      (strictVoronoiCell (fun k => EuclideanSpace.single k (1 : ℝ)) i) = (q : ℝ≥0∞)⁻¹ := by
  rw [stdGaussian_strictVoronoiCell (Real.sqrt_pos.2 zero_lt_two)
      fun _ _ => norm_single_sub_single, simplicialApex_single, translatedModelCell_zero,
    ← weightedMeasure_modelCell hq i, weightedMeasure_def, withDensity_exp_neg_gaussianWeight]

/-- **The total Gaussian perimeter of the simplicial cluster of the standard basis of a
three-dimensional space** is `3/(2√(2π))`. -/
theorem perimeter_simplicialCluster_single_three :
    (simplicialCluster (q := 3) (by norm_num) (Real.sqrt_pos.2 zero_lt_two)
      fun _ _ => norm_single_sub_single).perimeter =
      ENNReal.ofReal (3 / (2 * √(2 * Real.pi))) := by
  rw [perimeter_simplicialCluster, simplicialApex_single,
    GaussianModelThreeCells.modelCluster_three_perimeter]

section TwoPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : Fin 2 → E} {d : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For two points at distance `d > 0` the cell of the first is a half-space. -/
theorem strictVoronoiCell_two_zero (hd : 0 < d) :
    strictVoronoiCell p 0 =
      {y | ⟪y, d⁻¹ • (p 1 - p 0)⟫ < (‖p 1‖ ^ 2 - ‖p 0‖ ^ 2) / (2 * d)} := by
  ext y
  have h : dist y (p 0) < dist y (p 1) ↔ ‖y - p 0‖ ^ 2 < ‖y - p 1‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [mem_strictVoronoiCell, Fin.forall_fin_two, ne_eq, not_true_eq_false,
    IsEmpty.forall_iff, one_ne_zero, not_false_eq_true, forall_const, true_and, mem_ofPred_eq, h]
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_right,
    lt_div_iff₀ (by positivity), show d⁻¹ * (⟪y, p 1⟫ - ⟪y, p 0⟫) * (2 * d) =
      2 * (⟪y, p 1⟫ - ⟪y, p 0⟫) by field_simp]
  constructor <;> intro h <;> linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The unit vector from the first point to the second. -/
private theorem norm_inv_smul_sub (hd : 0 < d) (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    ‖d⁻¹ • (p 1 - p 0)‖ = 1 := by
  rw [norm_smul, hp 1 0 one_ne_zero, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_cancel₀ hd.ne']

/-- For two points, the measure of the first cell is `Φ(s)`. -/
theorem measureReal_strictVoronoiCell_two_zero (hd : 0 < d)
    (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    (stdGaussian E).real (strictVoronoiCell p 0) =
      cdf (gaussianReal 0 1) ((‖p 1‖ ^ 2 - ‖p 0‖ ^ 2) / (2 * d)) := by
  rw [strictVoronoiCell_two_zero hd,
    Probability.measureReal_stdGaussian_setOf_inner_lt (norm_inv_smul_sub hd hp)]

/-- For two points, the total Gaussian perimeter is `φ(s)`. -/
theorem perimeter_simplicialCluster_two (hd : 0 < d) (hp : ∀ i j, i ≠ j → ‖p i - p j‖ = d) :
    (simplicialCluster le_rfl hd hp).perimeter =
      ENNReal.ofReal (gaussianPDFReal 0 1 ((‖p 1‖ ^ 2 - ‖p 0‖ ^ 2) / (2 * d))) := by
  rw [Cluster.perimeter_eq_weightedPerimeter_cell_zero contDiff_gaussianWeight,
    ← gaussianPerimeter_def, simplicialCluster_cell, strictVoronoiCell_two_zero hd,
    gaussianPerimeter_setOf_inner_lt (norm_inv_smul_sub hd hp)]

end TwoPoints

end TauCeti.Examples.GaussianModelSimplicial
