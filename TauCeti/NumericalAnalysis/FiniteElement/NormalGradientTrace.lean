/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.Geometry.Euclidean.Altitude
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# The normal derivative trace bound for interior penalty methods

On a simplex of bounded shape ratio, the squared L² norm of the normal derivative of a
polynomial on a facet, multiplied by the facet diameter, is controlled by the Dirichlet
energy on the cell. The constant is uniform over all cells of all meshes with the given
shape bound at fixed dimension and degree. In dimension at least two this allows the
same penalty parameter on every mesh.

The scalar estimate converts `TauCeti.exists_discrete_trace` to squared integrals with
normalized surface measure. Applying it to the directional derivative in the fixed unit
normal direction costs no factor for the number of components.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, (38.10) and Lemma 38.6,
  p. 203.
-/

public section

open Affine MeasureTheory MvPolynomial
open scoped Gradient

namespace TauCeti

variable {d : ℕ} [NeZero d]

/-- The squared L² discrete trace inequality with Euclidean surface measure. The diameter
on the left is that of the whole cell, even for a facet of smaller diameter. -/
theorem exists_cellDiam_mul_setIntegral_sq_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ f ∈ polynomialsDegLE (Fin d) k, ∀ i : Fin (d + 1),
        K.cellDiam * (∫ x in (K.faceOpposite i).closedInterior, f x ^ 2 ∂μHE[d - 1]) ≤
          C ^ 2 * ∫ x in K.closedInterior, f x ^ 2 := by
  obtain ⟨B, hB, htrace⟩ := exists_discrete_trace (d := d) k (p := 2) one_le_two σ
  let a := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    μH[((d - 1 : ℕ) : ℝ)]
  refine ⟨Real.sqrt a * B, by positivity, fun K hK f hf i ↦ ?_⟩
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hmem := K.memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE hf 2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmem
  have ht := htrace K hK f hf i
  have hdim : ((d - 1 : ℕ) : ℝ) = d - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)), Nat.cast_one]
  rw [← hdim] at ht
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hmem.eLpNorm_ne_top) ht
  have hd := K.cellDiam_pos
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hd.le] at hsq
  norm_num [ENNReal.toReal_inv, Real.rpow_neg_one] at hsq
  have heq (μ : Measure (EuclideanSpace ℝ (Fin d))) :
      (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integral_norm_sq_eq_toReal_eLpNorm_sq (m := μ) hc.aestronglyMeasurable
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  simp only [heq]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
    (NNReal.coe_nonneg a)) hd.le).trans_eq ?_
  field_simp

/-- Uniform normal derivative trace bound for polynomials of degree at most `k`.
For every facet `F` of a shape-regular cell `K`, the same constant `C` gives
`h_F ‖∇p · n_F‖²_{L²(F)} ≤ C² ‖∇p‖²_{L²(K)}`. -/
theorem exists_normal_gradient_trace_bound (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ i, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
        (K.faceOpposite i).cellDiam *
          (∫ x in (K.faceOpposite i).closedInterior,
            normalComp (polyGradient p) (K.facetNormal i) x ^ 2 ∂μHE[d - 1]) ≤
          C ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) p) x‖ ^ 2 := by
  obtain ⟨C, hC, ht⟩ := exists_cellDiam_mul_setIntegral_sq_le (d := d) (k - 1) σ
  refine ⟨C, hC, fun K hK i p hp ↦ ?_⟩
  have hp' : polynomialEvalₗ (Fin d) p ∈ polynomialsDegLE (Fin d) k :=
    (polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2 ((mem_restrictTotalDegree _ _ _).1 hp)
  have hf := fderiv_apply_mem_polynomialsDegLE hp' (K.facetNormal i)
  have heq (x : EuclideanSpace ℝ (Fin d)) :
      normalComp (polyGradient p) (K.facetNormal i) x =
        fderiv ℝ (polynomialEvalₗ (Fin d) p) x (K.facetNormal i) := by
    simp [normalComp_def, fderiv_polynomialEvalₗ_apply, mul_comm]
  have hdiam : (K.faceOpposite i).cellDiam ≤ K.cellDiam := by
    simp only [Simplex.cellDiam_def]
    exact Metric.diam_mono (K.closedInterior_faceOpposite_subset_closedInterior i)
      K.isCompact_closedInterior.isBounded
  simp_rw [heq]
  refine (mul_le_mul_of_nonneg_right hdiam (integral_nonneg fun _ ↦ sq_nonneg _)).trans
    ((ht K hK _ hf i).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous
  have hg := (p.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero
  refine integral_mono ((hc.pow 2).continuousOn.integrableOn_compact K.isCompact_closedInterior)
    ((hg.norm.pow 2).continuousOn.integrableOn_compact K.isCompact_closedInterior) fun x ↦ ?_
  rw [← inner_gradient_left]
  exact sq_le_sq.mpr (by simpa [K.norm_facetNormal] using
    abs_real_inner_le_norm (∇ (polynomialEvalₗ (Fin d) p) x) (K.facetNormal i))

end TauCeti
