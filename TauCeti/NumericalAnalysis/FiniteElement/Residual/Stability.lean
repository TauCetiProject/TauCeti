/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.Real.Sqrt.Young
import TauCeti.MeasureTheory.Function.L2Space.Young
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.NormalGradientTrace
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Lipschitz dependence of the residual error indicator on the discrete function

For a fixed load `f` and piecewise constant coefficient `D`, the cell residual and normal flux
jumps depend affinely on the piecewise polynomial `q`. Their linear part is obtained by setting
`f = 0`. For a square-integrable load, the indicator `η_K(q)` is the weighted `L²` norm of these
residuals (`TauCeti.SimplicialMesh.residualIndicatorSq` is its square). For a measurable load
outside `L²(K)`, adding a polynomial leaves the cell residual outside `L²(K)`, so the volume
integral of its square is zero by convention. In either case the triangle inequality bounds
`|η_K(q') - η_K(q)|` by the zero-load indicator of `q' - q`.

In dimension `d ≥ 2`, assume `h ≤ σ ρ` and a degree bound on `q' - q` throughout the facet patch
`ω_K` consisting of the cell and its neighbours across facets. The inverse estimate and the
discrete trace inequality then give

`|η_K(q') - η_K(q)|² ≤ C ∑_{K' ∈ ω_K} ∫_{K'} |D_{K'} ∇(q' - q)|²`.

The constant `C` depends only on `d`, `σ` and the degree of `q' - q`. Summed over the cells this
gives, for every `δ > 0` and `|D_K| ≤ Λ`,

`∑_K η_K(q')² ≤ (1 + δ) ∑_K η_K(q)² + C Λ² (1 + 1/δ) ∑_K ∫_K |∇(q' - q)|²`.

This is the part of the estimator reduction in adaptive finite element methods that concerns a
fixed mesh.

The load only has to be measurable on the cells. In dimension one the bounds by the fluxes fail,
because adjacent intervals can have lengths in any ratio: let `D = 1` and `q = 0`, and let `q'` be
`0` on `[0, 1]` and `x - 1` on `[1, 1 + ε]`. For the load `0`, the jump of the derivative at `1`
gives `η_K(q')² = 1` on `K = [0, 1]`, but the integral of `|∇(q' - q)|²` is `ε`.

## Main results

* `TauCeti.SimplicialMesh.residualIndicatorSq_add_le`,
  `TauCeti.SimplicialMesh.sqrt_residualIndicatorSq_add_le`: the triangle inequality for the
  indicator, squared with a parameter `δ`, and as it stands.
* `TauCeti.SimplicialMesh.exists_residualIndicatorSq_zero_le`: the bound of the indicator for the
  load `0` by the fluxes on the facet patch.
* `TauCeti.SimplicialMesh.exists_abs_sqrt_residualIndicatorSq_sub_le`: the indicator is Lipschitz
  in the discrete function.
* `TauCeti.SimplicialMesh.exists_sum_residualIndicatorSq_le`: the estimate summed over the mesh.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto, K. G. Siebert, *Quasi-optimal convergence rate for an
  adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550; Corollary 4.4, p. 16
  of Preprint 009/2007, Institut für Mathematik, Universität Augsburg.
-/

public section

open MeasureTheory MvPolynomial
open scoped Gradient Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

section Triangle

variable (M : SimplicialMesh d) (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
  (q w : Fin M.numCells → MvPolynomial (Fin d) ℝ)

/-- **The triangle inequality for the squared residual indicator**, with a parameter `δ > 0`. The
second function enters with the load `0`. -/
theorem residualIndicatorSq_add_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin M.numCells}
    (hf : AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior)) {δ : ℝ} (hδ : 0 < δ) :
    M.residualIndicatorSq D (q + w) f i ≤
      (1 + δ) * M.residualIndicatorSq D q f i + (1 + δ⁻¹) * M.residualIndicatorSq D w 0 i := by
  have hpoly (p : MvPolynomial (Fin d) ℝ) : Continuous (polynomialEvalₗ (Fin d) p) :=
    (p.contDiff_polynomialEvalₗ (n := 0)).continuous
  have hcell := ((hpoly (polyDivergence ((D i).map C *ᵥ polyGradient (w
      i)))).continuousOn.memLp_restrict_of_subset_isCompact (M.cell i).isCompact_closedInterior
        (M.cell i).isClosed_closedInterior.measurableSet subset_rfl 2).integral_norm_add_sq_le
    (μ := volume.restrict (M.cell i).closedInterior) (hf.add
      (hpoly (polyDivergence ((D i).map C *ᵥ polyGradient (q i)))).aestronglyMeasurable) hδ
  have hfacet (a : Fin (d + 1)) := (((M.cell i).faceOpposite
    a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      (hpoly (M.normalFluxJump D w i a)).continuousOn 2).integral_norm_add_sq_le
        (hpoly (M.normalFluxJump D q i a)).aestronglyMeasurable hδ
  have h1 := mul_le_mul_of_nonneg_left hcell (sq_nonneg (M.cell i).cellSize)
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hfacet a)
    (M.cell i).cellSize_nonneg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  simp only [residualIndicatorSq_def, normalFluxJump_add, Real.norm_eq_abs, sq_abs, Pi.add_apply,
    Pi.zero_apply, map_add, Matrix.mulVec_add, zero_add, ← add_assoc] at h1 h2 ⊢
  linarith

/-- **The triangle inequality for the residual indicator.** The second function enters with the
load `0`. -/
theorem sqrt_residualIndicatorSq_add_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin M.numCells}
    (hf : AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior)) :
    √(M.residualIndicatorSq D (q + w) f i) ≤
      √(M.residualIndicatorSq D q f i) + √(M.residualIndicatorSq D w 0 i) :=
  (sqrt_le_sqrt_add_sqrt_iff (M.residualIndicatorSq_nonneg D q f i)
    (M.residualIndicatorSq_nonneg D w 0 i)).2 fun _ hδ ↦ M.residualIndicatorSq_add_le D q w hf hδ

end Triangle

/-- The jump of the normal flux over a facet is bounded by the fluxes on the facet patch, because
the two cells at a facet have comparable diameters if `d ≥ 2`. -/
private theorem exists_cellDiam_mul_setIntegral_normalFluxJump_sq_le (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (∀ j ∈ M.facetPatch i, (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
      ∀ (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
        (w : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      (∀ j ∈ M.facetPatch i, (w j).totalDegree ≤ k) → ∀ a,
        (M.cell i).cellDiam * (∫ x in ((M.cell i).faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (M.normalFluxJump D w i a) x ^ 2 ∂μHE[d - 1]) ≤
          B * ∑ j ∈ M.facetPatch i, ∫ x in (M.cell j).closedInterior,
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin d) (w j)) x)‖ ^ 2 := by
  obtain ⟨B, -, htrace⟩ := exists_cellDiam_mul_setIntegral_normalComp_sq_le (d := d) k σ
  refine ⟨2 * B ^ 2 * (1 + |σ|), by positivity, fun M i hσ D w hw a ↦ ?_⟩
  simp only [congrFun (toEuclideanCLM_gradient_polynomialEvalₗ _ _) _]
  set v : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ :=
    fun j ↦ (D j).map C *ᵥ polyGradient (w j)
  set E : Fin M.numCells → ℝ := fun j ↦ ∫ x in (M.cell j).closedInterior,
    ‖WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v j l) x‖ ^ 2
  have hE (j) : 0 ≤ E j := integral_nonneg fun _ ↦ sq_nonneg _
  cases hj : M.neighborFacet i a with
  | none =>
    have h0 : M.normalFluxJump D w i a = 0 := by
      rw [normalFluxJump_def, neighbor_def, hj, Option.map_none, Option.elim_none]
    simpa [h0] using mul_nonneg (by positivity : 0 ≤ 2 * B ^ 2 * (1 + |σ|))
      (Finset.sum_nonneg fun j (_ : j ∈ M.facetPatch i) ↦ hE j)
  | some p =>
    obtain ⟨j, b⟩ := p
    have hnb := M.neighbor_eq_some_of_neighborFacet_eq_some hj
    set n := (M.cell i).facetNormal a
    have hval (x) : polynomialEvalₗ (Fin d) (M.normalFluxJump D w i a) x =
        normalComp (v i) n x + -normalComp (v j) n x := by
      rw [normalFluxJump_eq_of_neighbor_eq_some D w hnb]
      simp [normalComp_def, v, n, mul_sub, ← sub_eq_add_neg]
    -- The discrete trace inequality on either side of the facet.
    have hside {l c} (hl : l ∈ M.facetPatch i) : (M.cell l).cellDiam *
        (∫ x in ((M.cell l).faceOpposite c).closedInterior, normalComp (v l) n x ^ 2 ∂μHE[d - 1]) ≤
          B ^ 2 * ∑ j ∈ M.facetPatch i, E j := by
      refine (htrace _ (hσ l hl) _ ((D l).mulVec_polyGradient_mem_polyFieldsTotalDegreeLE
        ((hw l hl).trans k.le_succ)) c n).trans ?_
      rw [(M.cell i).norm_facetNormal a, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hE j) hl) (sq_nonneg B)
    have h1 := hside (c := a) (M.self_mem_facetPatch i)
    have h2 := hside (c := b) (M.mem_facetPatch.2 (.inr ⟨a, hnb⟩))
    rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hj] at h2
    have hcmp := ((M.sharesFacet_iff_exists_neighborFacet_eq_some.2
      ⟨a, b, hj⟩).cellDiam_le_mul_cellDiam hd (hσ i (M.self_mem_facetPatch i))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self σ) (M.cell j).cellDiam_nonneg)
    have hmem (u : Fin d → MvPolynomial (Fin d) ℝ) :=
      ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        (continuous_normalComp u n).continuousOn 2
    have hsum := (hmem (v j)).neg.integral_norm_add_sq_le (hmem (v i)).aestronglyMeasurable
      one_pos
    simp only [Pi.neg_apply, Real.norm_eq_abs, sq_abs, neg_sq, inv_one, one_add_one_eq_two]
      at hsum
    have h3 := mul_le_mul_of_nonneg_right hcmp (integral_nonneg fun x ↦ sq_nonneg
      (normalComp (v j) n x) : 0 ≤ ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        normalComp (v j) n x ^ 2 ∂μHE[d - 1])
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg σ)
    have h5 := mul_le_mul_of_nonneg_left hsum (M.cell i).cellDiam_nonneg
    simp only [hval]
    linarith

/-- **The residual indicator for the load `0` is bounded by the fluxes.** Let `d ≥ 2`. There is
`C ≥ 0`, depending only on `d`, `k` and `σ`, such that if `h ≤ σ ρ` and `w` has degree at most
`k` on each cell of the facet patch, then
`η_K(w)² ≤ C ∑_{K' ∈ ω_K} ∫_{K'} |D_{K'} ∇w|²` for the load `0`, where `ω_K` is the facet patch
of the cell `K`. -/
theorem exists_residualIndicatorSq_zero_le (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (∀ j ∈ M.facetPatch i, (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
      ∀ (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
        (w : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      (∀ j ∈ M.facetPatch i, (w j).totalDegree ≤ k) →
        M.residualIndicatorSq D w 0 i ≤ C * ∑ j ∈ M.facetPatch i, ∫ x in (M.cell j).closedInterior,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin d) (w j)) x)‖ ^ 2 := by
  obtain ⟨c, hc, hsize⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le d σ
  obtain ⟨A, hA, hdiv⟩ := exists_sq_cellDiam_mul_setIntegral_fluxDivergence_sq_le (d := d) k σ
  obtain ⟨B, hB, hjump⟩ := exists_cellDiam_mul_setIntegral_normalFluxJump_sq_le (d := d) hd k σ
  refine ⟨c ^ 2 * A + c * ((d + 1) * B), by positivity, fun M i hσ D w hw ↦ ?_⟩
  set E : Fin M.numCells → ℝ := fun j ↦ ∫ x in (M.cell j).closedInterior,
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin d) (w j)) x)‖ ^ 2
  have hE : E i ≤ ∑ j ∈ M.facetPatch i, E j :=
    Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (M.self_mem_facetPatch i)
  have hs := (hsize (M.cell i)).1
  have hs0 := (M.cell i).cellSize_nonneg
  simp only [residualIndicatorSq_def, Pi.zero_apply, zero_add]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ (c * (M.cell i).cellDiam) ^ 2 * ∫ x in (M.cell i).closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence ((D i).map C *ᵥ polyGradient (w i))) x ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs 2)
            (integral_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ c ^ 2 * (A * E i) := by
          rw [mul_pow, mul_assoc]
          have hi := M.self_mem_facetPatch i
          exact mul_le_mul_of_nonneg_left (hdiv _ (hσ i hi) _ _ (hw i hi)) (sq_nonneg c)
      _ ≤ _ := by
          rw [mul_assoc]
          gcongr
  · calc _ ≤ (c * (M.cell i).cellDiam) * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (M.normalFluxJump D w i a) x ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_right hs
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ c * ∑ _a : Fin (d + 1), B * ∑ j ∈ M.facetPatch i, E j := by
          rw [mul_assoc, Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hjump M i hσ D w hw a) hc
      _ = _ := by
          simp
          ring

/-- **The residual indicator is Lipschitz in the discrete function.** Let `d ≥ 2`. There is `C ≥ 0`,
depending only on `d`, `k` and `σ`, such that if `h ≤ σ ρ` and `q' - q` has degree at most `k`
on each cell of the facet patch, then
`|η_K(q') - η_K(q)| ≤ C (∑_{K' ∈ ω_K} ∫_{K'} |D_{K'} ∇(q' - q)|²)^(1/2)`, where `ω_K` is the facet
patch of the cell `K`. -/
theorem exists_abs_sqrt_residualIndicatorSq_sub_le (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (∀ j ∈ M.facetPatch i, (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
      ∀ (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
        (q q' : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      (∀ j ∈ M.facetPatch i, (q' j - q j).totalDegree ≤ k) → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior) →
        |√(M.residualIndicatorSq D q' f i) - √(M.residualIndicatorSq D q f i)| ≤
          C * √(∑ j ∈ M.facetPatch i, ∫ x in (M.cell j).closedInterior,
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
              (∇ (polynomialEvalₗ (Fin d) (q' j - q j)) x)‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_residualIndicatorSq_zero_le (d := d) hd k σ
  refine ⟨√C, Real.sqrt_nonneg C, fun M i hσ D q q' hq f hf ↦ ?_⟩
  rw [← Real.sqrt_mul hC]
  have hw := Real.sqrt_le_sqrt (h M i hσ D (q' - q) hq)
  have h1 := M.sqrt_residualIndicatorSq_add_le D q (q' - q) hf
  have h2 := M.sqrt_residualIndicatorSq_add_le D q' (-(q' - q)) hf
  rw [add_sub_cancel] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel] at h2
  have hneg : M.residualIndicatorSq D (-(q' - q)) 0 i = M.residualIndicatorSq D (q' - q) 0 i := by
    simpa using M.residualIndicatorSq_neg D (q' - q) 0 i
  rw [hneg] at h2
  simp only [Pi.sub_apply] at hw
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Perturbation of the residual estimator on a fixed mesh.** Let `d ≥ 2`. There is `C ≥ 0`,
depending only on `d`, `k` and `σ`, such that on every mesh whose cells satisfy `h_K ≤ σ ρ_K`, for
every piecewise constant coefficient with `|D_K| ≤ Λ`, all piecewise polynomials `q`, `q'` whose
difference has degree at most `k`, and every `δ > 0`,
`∑_K η_K(q')² ≤ (1 + δ) ∑_K η_K(q)² + C Λ² (1 + δ⁻¹) ∑_K ∫_K |∇(q' - q)|²`. -/
theorem exists_sum_residualIndicatorSq_le (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (Λ : ℝ) (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Λ) →
      ∀ q q' : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (q' i - q i).totalDegree ≤ k) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior)) →
      ∀ δ : ℝ, 0 < δ →
        ∑ i, M.residualIndicatorSq D q' f i ≤ (1 + δ) * ∑ i, M.residualIndicatorSq D q f i +
          C * Λ ^ 2 * (1 + δ⁻¹) * ∑ i, ∫ x in (M.cell i).closedInterior,
            ‖∇ (polynomialEvalₗ (Fin d) (q' i - q i)) x‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_residualIndicatorSq_zero_le (d := d) hd k σ
  refine ⟨C * (d + 2), by positivity, fun M hσ Λ D hD q q' hq f hf δ hδ ↦ ?_⟩
  set G : Fin M.numCells → ℝ := fun i ↦ ∫ x in (M.cell i).closedInterior,
    ‖∇ (polynomialEvalₗ (Fin d) (q' i - q i)) x‖ ^ 2
  have hG (i) : 0 ≤ G i := integral_nonneg fun _ ↦ sq_nonneg _
  -- The indicator of the difference, in terms of the gradients on the facet patch.
  have hw (i) : M.residualIndicatorSq D (q' - q) 0 i ≤ C * ∑ j ∈ M.facetPatch i, Λ ^ 2 * G j := by
    refine (h M i (fun j _ ↦ hσ j) D (q' - q) (fun j _ ↦ hq j)).trans ?_
    gcongr with j
    have hc : Continuous (∇ (polynomialEvalₗ (Fin d) (q' j - q j))) :=
      ((q' j - q j).contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero
    refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)).integral_norm_apply_sq_le
      ((hc.norm.pow 2).continuousOn.integrableOn_compact
        (M.cell j).isCompact_closedInterior)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD j) 2) (hG j)
  -- Every cell lies in at most `d + 2` facet patches.
  have hpatch : ∑ i, ∑ j ∈ M.facetPatch i, Λ ^ 2 * G j ≤ (d + 2) * (Λ ^ 2 * ∑ j, G j) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := M.facetPatch)
      fun i j ↦ by simpa using M.mem_facetPatch_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mod_cast M.card_facetPatch_le j)
      (mul_nonneg (sq_nonneg Λ) (hG j))
  calc ∑ i, M.residualIndicatorSq D q' f i
      ≤ ∑ i, ((1 + δ) * M.residualIndicatorSq D q f i +
          (1 + δ⁻¹) * (C * ∑ j ∈ M.facetPatch i, Λ ^ 2 * G j)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hadd := M.residualIndicatorSq_add_le D q (q' - q) (hf i) hδ
        rw [add_sub_cancel] at hadd
        exact hadd.trans (by gcongr; exact hw i)
    _ = (1 + δ) * ∑ i, M.residualIndicatorSq D q f i +
          (1 + δ⁻¹) * (C * ∑ i, ∑ j ∈ M.facetPatch i, Λ ^ 2 * G j) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 + δ) * ∑ i, M.residualIndicatorSq D q f i +
          (1 + δ⁻¹) * (C * ((d + 2) * (Λ ^ 2 * ∑ j, G j))) := by gcongr
    _ = _ := by ring

end TauCeti.SimplicialMesh
