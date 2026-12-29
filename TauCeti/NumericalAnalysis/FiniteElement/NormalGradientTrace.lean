/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate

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
`TauCeti.SimplicialMesh.exists_hasGradTrace` states the bound for whole meshes, in the form
that the interior penalty estimates assume.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, (38.10) and Lemma 38.6,
  p. 203.
-/

public section

open Affine MeasureTheory MvPolynomial
open scoped Gradient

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

/-- On all meshes with shape bound `σ`, the discrete trace inequality for gradients of polynomials
of degree at most `k` holds with one constant. -/
theorem SimplicialMesh.exists_hasGradTrace (k : ℕ) (σ : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasGradTrace k c := by
  obtain ⟨c, hc, h⟩ := exists_normal_gradient_trace_bound (d := d) k σ
  exact ⟨c, hc, fun M hM ↦ M.hasGradTrace_iff.mpr fun i ↦ h (M.cell i) (hM i)⟩

end TauCeti
