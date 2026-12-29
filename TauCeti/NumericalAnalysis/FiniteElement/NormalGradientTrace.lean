/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.MvPolynomial.Divergence
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial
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

More generally, a component `⟪B ∇r, ν⟫` of the flux of a polynomial `r` under a constant matrix `B`
is controlled on a facet by the Dirichlet energy on the cell
(`TauCeti.exists_cellDiam_mul_setIntegral_inner_toEuclideanCLM_gradient_sq_le`), and the normal
derivative is the case `B = 1` with `ν` the unit normal
(`TauCeti.exists_normal_gradient_trace_bound`). The scalar estimate converts
`TauCeti.exists_discrete_trace` to squared integrals with normalized surface measure. Applying it
to one component of the flux costs no factor for the number of components.
`TauCeti.SimplicialMesh.exists_hasGradTrace` states the bound for whole meshes, in the form
that the interior penalty estimates assume.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II*, Springer, 2021, (38.10) and Lemma 38.6,
  p. 203.
-/

public section

open Affine MeasureTheory MvPolynomial
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} [NeZero d]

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
    have hcont := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp
      ((r.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero)
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs,
      LinearIsometryEquiv.norm_map, Function.comp_apply] using
      (InnerProductSpace.toDual ℝ _ ν).integral_norm_apply_sq_le
        ((hcont.norm.pow 2).continuousOn.integrableOn_compact K.isCompact_closedInterior)
  calc _ ≤ c ^ 2 * (‖ν‖ ^ 2 *
        (Lam ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2)) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = _ := by ring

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
  obtain ⟨c, hc, ht⟩ := exists_cellDiam_mul_setIntegral_inner_toEuclideanCLM_gradient_sq_le d k σ 1
  refine ⟨√c, Real.sqrt_nonneg c, fun K hK i p hp ↦ ?_⟩
  have heq (x : EuclideanSpace ℝ (Fin d)) : normalComp (polyGradient p) (K.facetNormal i) x =
      ⟪∇ (polynomialEvalₗ (Fin d) p) x, K.facetNormal i⟫ := by
    simp [normalComp_def, inner_gradient_left, fderiv_polynomialEvalₗ_apply, mul_comm]
  have hdiam : (K.faceOpposite i).cellDiam ≤ K.cellDiam := by
    simp only [Simplex.cellDiam_def]
    exact Metric.diam_mono (K.closedInterior_faceOpposite_subset_closedInterior i)
      K.isCompact_closedInterior.isBounded
  simp_rw [heq]
  refine (mul_le_mul_of_nonneg_right hdiam (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
  simpa [K.norm_facetNormal, Real.sq_sqrt hc] using
    ht K hK 1 (by simp) p ((mem_restrictTotalDegree _ _ _).1 hp) i (K.facetNormal i)

/-- On all meshes with shape bound `σ`, the discrete trace inequality for gradients of polynomials
of degree at most `k` holds with one constant. -/
theorem SimplicialMesh.exists_hasGradTrace (k : ℕ) (σ : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasGradTrace k c := by
  obtain ⟨c, hc, h⟩ := exists_normal_gradient_trace_bound (d := d) k σ
  exact ⟨c, hc, fun M hM ↦ M.hasGradTrace_iff.mpr fun i ↦ h (M.cell i) (hM i)⟩

end TauCeti
