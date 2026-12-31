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
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate

/-!
# The normal derivative trace bound for interior penalty methods

On a simplex of bounded shape ratio, the squared L² norm of the normal derivative of a
polynomial on a facet, multiplied by the facet diameter, is controlled by the Dirichlet
energy on the cell. The constant is uniform over all cells of all meshes with the given
shape bound at fixed dimension and degree. In dimension at least two this allows the
same penalty parameter on every mesh.

The scalar estimate converts `TauCeti.exists_discrete_trace` to squared integrals with
normalized surface measure. Applying it to the component of a polynomial vector field in a fixed
direction costs no factor for the number of components
(`TauCeti.exists_cellDiam_mul_setIntegral_normalComp_sq_le`). The normal derivative of a polynomial
is the case of a gradient field and a unit normal.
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

/-- **Discrete trace inequality for one component of a vector field.** For every `k` and `σ` there
is `C ≥ 0` such that for every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K`, every polynomial vector
field `v` with components of total degree at most `k`, every facet `F` of `K` and every vector `n`,
`h_K ‖v · n‖²_{L²(F)} ≤ C² ‖n‖² ‖v‖²_{L²(K)}`. -/
theorem exists_cellDiam_mul_setIntegral_normalComp_sq_le (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polyFieldsTotalDegreeLE (Fin d) ℝ k,
        ∀ (i : Fin (d + 1)) (n : EuclideanSpace ℝ (Fin d)),
          K.cellDiam *
              (∫ x in (K.faceOpposite i).closedInterior, normalComp v n x ^ 2 ∂μHE[d - 1]) ≤
            C ^ 2 * ‖n‖ ^ 2 * ∫ x in K.closedInterior,
              ‖WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x‖ ^ 2 := by
  obtain ⟨C, hC, htrace⟩ := exists_cellDiam_mul_setIntegral_sq_le (d := d) k σ
  refine ⟨C, hC, fun K hK v hv i n ↦ ?_⟩
  have hmem : normalComp v n ∈ polynomialsDegLE (Fin d) k := by
    have : normalComp v n = ∑ l, n l • polynomialEvalₗ (Fin d) (v l) := by
      ext x
      simp [normalComp_def]
    rw [this]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2 (mem_polyFieldsTotalDegreeLE.1 hv l))
  refine (htrace K hK _ hmem i).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  rw [← integral_const_mul]
  refine integral_mono (((continuous_normalComp v n).pow 2).continuousOn.integrableOn_compact
    K.isCompact_closedInterior) ((continuous_const.mul ((contDiff_toLp_polynomialEvalₗ (m := 0)
      v).continuous.norm.pow 2)).continuousOn.integrableOn_compact K.isCompact_closedInterior)
        fun x ↦ ?_
  simp only
  rw [normalComp_eq_inner, ← sq_abs, ← mul_pow, mul_comm ‖n‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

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
  obtain ⟨C, hC, ht⟩ := exists_cellDiam_mul_setIntegral_normalComp_sq_le (d := d) k σ
  refine ⟨C, hC, fun K hK i p hp ↦ ?_⟩
  have hgrad : polyGradient p ∈ polyFieldsTotalDegreeLE (Fin d) ℝ k :=
    mem_polyFieldsTotalDegreeLE.2 fun l ↦ by
      rw [polyGradient_apply]
      exact (totalDegree_pderiv_le l p).trans
        ((Nat.sub_le _ _).trans ((mem_restrictTotalDegree _ _ _).1 hp))
  have hdiam : (K.faceOpposite i).cellDiam ≤ K.cellDiam := by
    simp only [Simplex.cellDiam_def]
    exact Metric.diam_mono (K.closedInterior_faceOpposite_subset_closedInterior i)
      K.isCompact_closedInterior.isBounded
  refine (mul_le_mul_of_nonneg_right hdiam (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
  have heq (x : EuclideanSpace ℝ (Fin d)) :
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (polyGradient p l) x) =
        ∇ (polynomialEvalₗ (Fin d) p) x := by
    ext l
    simp [p.gradient_polynomialEvalₗ, Pi.single_apply]
  simpa only [heq, K.norm_facetNormal, one_pow, mul_one] using ht K hK _ hgrad i (K.facetNormal i)

/-- On all meshes with shape bound `σ`, the discrete trace inequality for gradients of polynomials
of degree at most `k` holds with one constant. -/
theorem SimplicialMesh.exists_hasGradTrace (k : ℕ) (σ : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasGradTrace k c := by
  obtain ⟨c, hc, h⟩ := exists_normal_gradient_trace_bound (d := d) k σ
  exact ⟨c, hc, fun M hM ↦ M.hasGradTrace_iff.mpr fun i ↦ h (M.cell i) (hM i)⟩

end TauCeti
