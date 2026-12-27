/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.Divergence
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

The same argument bounds a component of the flux `B ∇r` of a polynomial under a constant matrix on a
facet by the Dirichlet energy on the cell
(`TauCeti.exists_cellDiam_mul_setIntegral_inner_toEuclideanCLM_gradient_sq_le`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, (38.10) and Lemma 38.6,
  p. 203.
-/

public section

open Affine MeasureTheory MvPolynomial
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} [NeZero d]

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
  have hg := (p.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero
  simpa only [InnerProductSpace.toDual_apply_apply, inner_gradient_right, conj_trivial,
    Real.norm_eq_abs, sq_abs, LinearIsometryEquiv.norm_map, K.norm_facetNormal, one_pow, one_mul]
    using (InnerProductSpace.toDual ℝ _ (K.facetNormal i)).integral_norm_apply_sq_le
      (f := ∇ (polynomialEvalₗ (Fin d) p))
      ((hg.norm.pow 2).continuousOn.integrableOn_compact K.isCompact_closedInterior)

/-- **Discrete trace inequality for a component of a polynomial flux.** For every degree bound `k`
and all real `σ`, `Λ` there is `c ≥ 0` such that
`h_K ‖⟪B ∇r, ν⟫‖²_{L²(F)} ≤ c ‖ν‖² ‖∇r‖²_{L²(K)}` for every facet `F` of a `d`-simplex `K` of `ℝᵈ`
with `h_K ≤ σ ρ_K`, every constant matrix `B` with `‖B‖ ≤ Λ`, every polynomial `r` of degree at most
`k` and every vector `ν`. -/
theorem exists_cellDiam_mul_setIntegral_inner_toEuclideanCLM_gradient_sq_le (d : ℕ) [NeZero d]
    (k : ℕ) (σ Lam : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (B : Matrix (Fin d) (Fin d) ℝ),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Lam →
        ∀ r : MvPolynomial (Fin d) ℝ, r.totalDegree ≤ k → ∀ (a : Fin (d + 1))
        (ν : EuclideanSpace ℝ (Fin d)),
        K.cellDiam * (∫ x in (K.faceOpposite a).closedInterior,
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x), ν⟫ ^ 2
              ∂μHE[d - 1]) ≤
          c * ‖ν‖ ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
  obtain ⟨c, _, htr⟩ := exists_cellDiam_mul_setIntegral_sq_le (d := d) (k - 1) σ
  refine ⟨c ^ 2 * Lam ^ 2, by positivity, fun K hK B hB r hr a ν ↦ ?_⟩
  refine (htr K hK _ (inner_toEuclideanCLM_gradient_mem_polynomialsDegLE hr B ν) a).trans ?_
  have hflux := K.setIntegral_norm_toEuclideanCLM_gradient_sq_le (μ := volume) hB r
  have hcs : ∫ x in K.closedInterior,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x), ν⟫ ^ 2 ≤
        ‖ν‖ ^ 2 * ∫ x in K.closedInterior,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((((Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp
        ((r.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero)).norm.pow
          2).const_mul _).continuousOn.integrableOn_compact K.isCompact_closedInterior
    · dsimp only
      rw [← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ‖ν‖ * _), mul_comm]
      exact abs_real_inner_le_norm _ _
  calc _ ≤ c ^ 2 * (‖ν‖ ^ 2 *
        (Lam ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2)) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = _ := by ring

end TauCeti
