/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Refinement
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.NormalGradientTrace
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Reduction of the residual error estimator under refinement

Let `u_h` be a piecewise polynomial on a conforming simplicial mesh `M`, given by a polynomial `q_i`
on every cell `K_i`, and let `D_i` be the constant value on `K_i` of a diffusion coefficient. The
residual a posteriori error estimator for the equation `-div(A ∇u) = f` sums the squared indicators

`η_i(q)² = |K_i|^(2/d) ‖f + div(D_i ∇q_i)‖²_{L²(K_i)}
  + |K_i|^(1/d) ∑_a ‖[D ∇q]_{i,a}‖²_{L²(F_{i,a})}`,

where `F_{i,a}` is the facet of `K_i` opposite its vertex `a` and
`[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux to the cell `K_j`
across it, which is `0` on a boundary facet (`TauCeti.SimplicialMesh.residualIndicatorSq` and
`TauCeti.SimplicialMesh.normalFluxJump`). An adaptive method marks cells that carry a fixed
fraction of the estimator, refines them, and computes a new discrete function `u_h'` on the refined
mesh `M'`. The estimator is the square root of `∑_i η_i²`, and the results below are about this sum
of squares, the squared estimator. This file shows that it then decreases by a fixed factor, up to
the squared distance of the two discrete functions:

* `TauCeti.SimplicialMesh.IsRefinement.sum_residualIndicatorSq_le`: for a fixed discrete function
  and `f` square integrable on the cells, the squared estimator decreases by a fixed fraction of the
  squared indicators of the marked cells, whose weights `|K_i|^(1/d)` have shrunk;
* `TauCeti.SimplicialMesh.exists_sum_residualIndicatorSq_le_add`: on a fixed shape-regular mesh, a
  Young-type perturbation bound for the squared estimator. For `δ > 0`, changing the discrete
  function costs a factor `1 + δ` and `1 + δ⁻¹` times a multiple of the squared broken energy norm
  of the change, by an inverse estimate for the cell residuals and a discrete trace inequality for
  the jumps;
* `TauCeti.SimplicialMesh.exists_estimator_reduction`: the two combine to the
  **estimator reduction**
  `∑_j η'_j(u_h')² ≤ ϱ ∑_i η_i(u_h)² + C ‖∇(u_h' - u_h)‖²` with `ϱ < 1`.

The estimator alone need not decrease, because `u_h'` differs from `u_h`. No Galerkin property is
needed here. It enters when the result is applied: if the diffusion coefficient is symmetric and
coercive and `u_h`, `u_h'` are the Galerkin solutions in nested spaces, then the squared energy
error drops by exactly the squared energy norm of `u_h' - u_h`. Together with the reliability of the
estimator, which bounds the energy error by the estimator, estimator reduction then gives the
contraction of a weighted sum of squared energy error and squared estimator. This is how it enters
the convergence proof for adaptive finite element methods.

The assumption `d ≥ 2` enters the perturbation bound. A jump is measured with the size of one cell
and the energy of its neighbour, and cells sharing a facet have comparable diameters by shape
regularity alone only if the facet has two different vertices.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate for an
  adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550; Corollary 4.4, p. 16
  of Preprint 009/2007, Institut für Mathematik, Universität Augsburg.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, §34.4.
-/

public section

open MeasureTheory Set MvPolynomial Affine
open scoped ENNReal RealInnerProductSpace Gradient Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

/-! ### Changing the discrete function on a fixed mesh -/

/-- The scaled facet residual is bounded by the energies of the two adjacent cells. -/
private theorem exists_cellSize_mul_setIntegral_normalFluxJump_sq_le (hd : 2 ≤ d) (k : ℕ)
    (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ r : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (r i).totalDegree ≤ k) →
      ∀ i a, (M.cell i).cellSize * (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D r i a) x ^ 2 ∂μHE[d - 1]) ≤
        (M.neighborFacet i a).elim 0 fun p ↦
          A * (∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r i)) x‖ ^ 2) +
          A * (∫ x in (M.cell p.1).closedInterior,
            ‖∇ (polynomialEvalₗ (Fin d) (r p.1)) x‖ ^ 2) := by
  obtain ⟨c, hc, hsize⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le d σ
  obtain ⟨B, hB, htr⟩ :=
    exists_cellDiam_mul_setIntegral_inner_toEuclideanCLM_gradient_sq_le d k σ Lam
  refine ⟨2 * (c * ((1 + |σ|) * B)), by positivity, fun M hσ D hD r hr i a ↦ ?_⟩
  simp only [polynomialEvalₗ_normalFluxJump]
  rw [M.neighbor_def]
  cases hn : M.neighborFacet i a with
  | none => simp
  | some p =>
    obtain ⟨j, b⟩ := p
    simp only [Option.map_some, Option.elim_some]
    set E : Fin M.numCells → ℝ := fun l ↦
      ∫ x in (M.cell l).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r l)) x‖ ^ 2
    set F := ((M.cell i).faceOpposite a).closedInterior with hF
    set g : Fin M.numCells → EuclideanSpace ℝ (Fin d) → ℝ := fun l x ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D l) (∇ (polynomialEvalₗ (Fin d) (r l)) x),
        (M.cell i).facetNormal a⟫
    have hσ0 := (M.cell i).pos_of_cellDiam_le_mul_cellInball (hσ i)
    have hgint (l : Fin M.numCells) : IntegrableOn (fun x ↦ g l x ^ 2) F μHE[d - 1] :=
      (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_inner_toEuclideanCLM_gradient
        (r l) (D l) _ 2).integrable_sq
    -- The trace inequality on each of the two cells, with the diameter of `i`.
    have hbound (l : Fin M.numCells) (e : Fin (d + 1))
        (hl : ((M.cell l).faceOpposite e).closedInterior = F)
        (hh : (M.cell i).cellDiam ≤ (1 + |σ|) * (M.cell l).cellDiam) :
        (M.cell i).cellSize * (∫ x in F, g l x ^ 2 ∂μHE[d - 1]) ≤
          c * ((1 + |σ|) * B) * E l := by
      have ht := htr (M.cell l) (hσ l) (D l) (hD l) (r l) (hr l) e ((M.cell i).facetNormal a)
      rw [hl, (M.cell i).norm_facetNormal, one_pow, mul_one] at ht
      calc _ ≤ c * ((1 + |σ|) * (M.cell l).cellDiam) * ∫ x in F, g l x ^ 2 ∂μHE[d - 1] := by
            gcongr
            exact (hsize _).1.trans (by gcongr)
        _ = c * (1 + |σ|) * ((M.cell l).cellDiam * ∫ x in F, g l x ^ 2 ∂μHE[d - 1]) := by ring
        _ ≤ _ := by rw [← mul_assoc c, mul_assoc _ B]; gcongr
    have hdi := (M.cell i).cellDiam_nonneg
    have hdj := (M.cell j).cellDiam_nonneg
    have hi := hbound i a hF.symm (by nlinarith [abs_nonneg σ])
    have hj := hbound j b (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn)
      ((((M.sharesFacet_iff_exists_neighborFacet_eq_some.2 ⟨a, b, hn⟩).cellDiam_le_mul_cellDiam hd
        (hσ i))).trans (by nlinarith [le_abs_self σ]))
    have hadd := TauCeti.MeasureTheory.setIntegral_norm_add_sq_le (μ := μHE[d - 1]) (s := F)
      (g := g i) (h := fun x ↦ -g j x) (by simpa using hgint i) (by simpa using hgint j)
    simp only [Real.norm_eq_abs, sq_abs, abs_neg, ← sub_eq_add_neg] at hadd
    simp only [inner_sub_left]
    linarith [mul_le_mul_of_nonneg_left hadd (M.cell i).cellSize_nonneg]

/-- The residual indicators of a family of polynomials without right-hand side are bounded by its
broken energy. -/
private theorem exists_sum_residualIndicatorSq_zero_le (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ r : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (r i).totalDegree ≤ k) →
      ∑ i, M.residualIndicatorSq D r 0 i ≤
        A * ∑ i, ∫ x in (M.cell i).closedInterior,
          ‖∇ (polynomialEvalₗ (Fin d) (r i)) x‖ ^ 2 := by
  obtain ⟨c, _, hsize⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le d σ
  obtain ⟨B, hB, hdiv⟩ := exists_sq_cellDiam_mul_setIntegral_polyDivergence_sq_le d k σ Lam
  obtain ⟨A, hA, hjump⟩ := exists_cellSize_mul_setIntegral_normalFluxJump_sq_le hd k σ Lam
  refine ⟨c ^ 2 * B + 2 * ((d + 1) * A), by positivity, fun M hσ D hD r hr ↦ ?_⟩
  set E : Fin M.numCells → ℝ := fun l ↦
    ∫ x in (M.cell l).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r l)) x‖ ^ 2
  have hE (l : Fin M.numCells) : 0 ≤ E l := integral_nonneg fun _ ↦ sq_nonneg _
  have hcell (i : Fin M.numCells) :
      (M.cell i).cellSize ^ 2 * (∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d)
        (polyDivergence ((D i).map C *ᵥ polyGradient (r i))) x ^ 2) ≤ c ^ 2 * B * E i := by
    have hs := (M.cell i).cellSize_nonneg
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (hsize (M.cell i)).1 2)
      (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdiv _ (hσ i) _ (hD i) _ (hr i)) (sq_nonneg c)
  have hfacet : ∑ i, ∑ a, (M.cell i).cellSize *
      (∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D r i a) x ^ 2 ∂μHE[d - 1]) ≤
      2 * ((d + 1) * A) * ∑ i, E i := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
      hjump M hσ D hD r hr i a).trans ?_
    refine (M.sum_elim_neighborFacet_add_le fun i ↦ mul_nonneg hA (hE i)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  simp only [residualIndicatorSq_def, Pi.zero_apply, zero_add]
  simp only [Finset.mul_sum] at hfacet ⊢
  rw [Finset.sum_add_distrib]
  refine (add_le_add (Finset.sum_le_sum fun i _ ↦ hcell i) hfacet).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The residual indicators under a change of the discrete function.** For `d ≥ 2`, a degree bound
`k`, a shape bound `σ` and a coefficient bound `Λ` there is `C ≥ 0` such that, on every mesh with
`h_K ≤ σ ρ_K`, for cellwise constant coefficients `D_i` with `‖D_i‖ ≤ Λ`, for all families `q`, `q'`
of polynomials on the cells with `q'_i - q_i` of degree at most `k`, for every `f` that is almost
everywhere strongly measurable on each cell, and for every `δ > 0`,
`∑_i η_i(q')² ≤ (1 + δ) ∑_i η_i(q)² + (1 + δ⁻¹) C ∑_i ‖∇(q'_i - q_i)‖²_{L²(K_i)}`, where
`η_i(q)²` is the squared residual indicator `TauCeti.SimplicialMesh.residualIndicatorSq`. The
function `f` need not be square integrable: `‖f + div(D_i ∇q_i)‖²_{L²(K_i)}` stands for the Bochner
integral of the square, which is `0` if the residual is not square integrable on `K_i`. That happens
for `q` and `q'` on the same cells. -/
theorem exists_sum_residualIndicatorSq_le_add (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior)) →
      ∀ q q' : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (q' i - q i).totalDegree ≤ k) →
      ∀ δ : ℝ, 0 < δ →
        ∑ i, M.residualIndicatorSq D q' f i ≤ (1 + δ) * ∑ i, M.residualIndicatorSq D q f i +
          (1 + δ⁻¹) * (A * ∑ i, ∫ x in (M.cell i).closedInterior,
            ‖∇ (polynomialEvalₗ (Fin d) (q' i - q i)) x‖ ^ 2) := by
  obtain ⟨A, hA, hres⟩ := exists_sum_residualIndicatorSq_zero_le hd k σ Lam
  refine ⟨A, hA, fun M hσ D hD f hf q q' hq δ hδ ↦ ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hres M hσ D hD (fun i ↦ q' i - q i) hq) (by positivity)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hs := (M.cell i).cellSize_nonneg
  let g (p : Fin M.numCells → MvPolynomial (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    polynomialEvalₗ (Fin d) (polyDivergence ((D i).map C *ᵥ polyGradient (p i)))
  have hg (p) : MemLp (g p) 2 (volume.restrict (M.cell i).closedInterior) := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ _ 2
  have hJ (p a) := ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
    (M.normalFluxJump D p i a) 2
  have hcell := TauCeti.MeasureTheory.integral_norm_add_sq_le
    ((hf i).add (hg q).aestronglyMeasurable) (hg fun l ↦ q' l - q l) hδ
  have hfacet (a : Fin (d + 1)) := TauCeti.MeasureTheory.integral_norm_add_sq_le
    (hJ q a).aestronglyMeasurable (hJ (fun l ↦ q' l - q l) a) hδ
  have hdiv (x : EuclideanSpace ℝ (Fin d)) :
      f x + g q x + g (fun l ↦ q' l - q l) x = f x + g q' x := by
    simp only [g, map_sub, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hjump (a : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x +
        polynomialEvalₗ (Fin d) (M.normalFluxJump D (fun l ↦ q' l - q l) i a) x =
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q' i a) x := by
    simp only [polynomialEvalₗ_normalFluxJump]
    cases M.neighbor i a with
    | none => simp
    | some j =>
      simp only [Option.elim_some, MvPolynomial.gradient_polynomialEvalₗ_sub]
      simp only [map_sub, ← inner_add_left]
      congr 1
      abel
  simp only [Pi.add_apply, hdiv, Real.norm_eq_abs, sq_abs] at hcell
  simp only [hjump, Real.norm_eq_abs, sq_abs] at hfacet
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hfacet a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [residualIndicatorSq_def, Pi.zero_apply, zero_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left hcell (by positivity))
    (mul_le_mul_of_nonneg_left hsum hs)).trans_eq ?_
  simp only [g]
  ring

/-! ### Refining the mesh for a fixed discrete function -/

variable {M M' : SimplicialMesh d}

/-- The facet residuals of the subcells of a cell are bounded by those of the cell, for the same
discrete function. The facets between two subcells contribute nothing. -/
private theorem IsRefinement.sum_setIntegral_normalFluxJump_sq_le (h : M.IsRefinement M')
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (i : Fin M.numCells) :
    ∑ j with h.parent j = i, ∑ b, (∫ x in ((M'.cell j).faceOpposite b).closedInterior,
        polynomialEvalₗ (Fin d) (M'.normalFluxJump (D ∘ h.parent) (q ∘ h.parent) j b) x ^ 2
          ∂μHE[d - 1]) ≤
      ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1] := by
  classical
  let T : Fin M'.numCells × Fin (d + 1) → Fin (d + 1) → ℝ := fun p a ↦
    ∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1]
  have hT (p a) : 0 ≤ T p a := integral_nonneg fun _ ↦ sq_nonneg _
  let P : Fin M'.numCells × Fin (d + 1) → Fin (d + 1) → Prop := fun p a ↦
    ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆ ((M.cell i).faceOpposite a).closedInterior
  -- A facet of a subcell separates two subcells, or it has the jump of a facet of the cell.
  have hle (p : Fin M'.numCells × Fin (d + 1)) (hp : h.parent p.1 = i) :
      (∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, polynomialEvalₗ (Fin d)
        (M'.normalFluxJump (D ∘ h.parent) (q ∘ h.parent) p.1 p.2) x ^ 2 ∂μHE[d - 1]) ≤
          ∑ a, if P p a then T p a else 0 := by
    subst hp
    have h0 (a : Fin (d + 1)) : 0 ≤ if P p a then T p a else 0 := by
      split_ifs
      exacts [hT p a, le_rfl]
    rcases h.neighbor_eq_some_or_exists_subset_faceOpposite p.1 p.2 with
      ⟨j', hj', hpar⟩ | ⟨a, hF, hν, hn⟩
    · refine le_of_eq_of_le ?_ (Finset.sum_nonneg fun a _ ↦ h0 a)
      simp [normalFluxJump_eq_of_neighbor_eq_some _ _ hj', hpar]
    · refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun a _ ↦ h0 a) (Finset.mem_univ a))
      rw [ite_eq_left hF]
      simp only [T, normalFluxJump_def, ← hn, Option.elim_map, Function.comp_def, hν]
  rw [← Finset.sum_product', ← Finset.filter_product_left, Finset.univ_product_univ]
  refine (Finset.sum_le_sum fun p hp ↦ hle p (Finset.mem_filter.1 hp).2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_filter]
  exact (h.sum_setIntegral_faceOpposite
    (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
      _ 2).integrable_sq).le

/-- The indicators of the subcells of a cell `i` add up to at most `t` times the indicator of `i`,
if the sizes of the subcells are at most `t` times the size of `i`. -/
private theorem IsRefinement.sum_residualIndicatorSq_le_mul (h : M.IsRefinement M')
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i : Fin M.numCells}
    (hf : MemLp f 2 (volume.restrict (M.cell i).closedInterior)) {t : ℝ}
    (hsize : ∀ j, h.parent j = i → (M'.cell j).cellSize ≤ t * (M.cell i).cellSize) :
    ∑ j with h.parent j = i, M'.residualIndicatorSq (D ∘ h.parent) (q ∘ h.parent) f j ≤
      t * M.residualIndicatorSq D q f i := by
  set s := (M.cell i).cellSize with hsdef
  have hle (j : Fin M'.numCells) (hj : h.parent j = i) : (M'.cell j).cellSize ≤ s := by
    rw [hsdef, Affine.Simplex.cellSize_def, Affine.Simplex.cellSize_def]
    exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (h.parent_eq_iff.1 hj)
      (M.cell i).isCompact_closedInterior.measure_lt_top.ne) (by positivity)
  have hts : 0 ≤ t * s := by
    obtain ⟨j, hj⟩ := h.parent_surjective i
    exact (M'.cell j).cellSize_nonneg.trans (hsize j hj)
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    polynomialEvalₗ (Fin d) (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) with hgdef
  have hg : MemLp g 2 (volume.restrict (M.cell i).closedInterior) := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ _ 2
  have hcell := h.sum_setIntegral_closedInterior (f := fun x ↦ (f x + g x) ^ 2)
    (hf.add hg).integrable_sq
  have hfacet := h.sum_setIntegral_normalFluxJump_sq_le D q i
  simp only [residualIndicatorSq_def]
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ j with h.parent j = i, t * s ^ 2 *
          ∫ x in (M'.cell j).closedInterior, (f x + g x) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain rfl := (Finset.mem_filter.1 hj).2
          refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
          rw [sq, sq, ← mul_assoc]
          exact mul_le_mul (hsize j rfl) (hle j rfl) (M'.cell j).cellSize_nonneg hts
      _ = _ := by rw [← Finset.mul_sum, hcell]; ring
  · refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (hsize j (Finset.mem_filter.1 hj).2)
      (Finset.sum_nonneg fun b _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hfacet hts

/-- **Refinement reduces the residual indicators of a fixed function.** Let `M'` be a refinement of
`M`, let `S` be a set of marked cells of `M`, and let every cell of `M'` in a marked cell `K_i` have
volume at most `κ |K_i|`. Let `f` be square integrable on every cell of `M`. For cellwise constant
coefficients `D_i` and a piecewise polynomial `q` on `M`, the squared residual indicators on the two
meshes satisfy
`∑_j η'_j(q)² ≤ ∑_i η_i(q)² - (1 - κ^(1/d)) ∑_{i ∈ S} η_i(q)²`. Here the subcell `j` carries the
coefficient and the polynomial of its parent. The jumps of the normal flux vanish on the facets that
separate two subcells of the same cell, so no new facet residuals arise. -/
theorem IsRefinement.sum_residualIndicatorSq_le (h : M.IsRefinement M')
    {S : Finset (Fin M.numCells)} {κ : ℝ}
    (hS : ∀ j, h.parent j ∈ S → volume.real (M'.cell j).closedInterior ≤
      κ * volume.real (M.cell (h.parent j)).closedInterior)
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp f 2 (volume.restrict (M.cell i).closedInterior))
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    ∑ j, M'.residualIndicatorSq (D ∘ h.parent) (q ∘ h.parent) f j ≤
      ∑ i, M.residualIndicatorSq D q f i -
        (1 - κ ^ (d : ℝ)⁻¹) * ∑ i ∈ S, M.residualIndicatorSq D q f i := by
  classical
  have hd : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  -- A marked cell has a subcell, so its volume ratio is nonnegative.
  have hκ {i : Fin M.numCells} (hi : i ∈ S) : 0 ≤ κ := by
    obtain ⟨j, rfl⟩ := h.parent_surjective i
    exact nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hS j hi))
      (ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
        ((M.cell _).interior_closedInterior_nonempty finrank_euclideanSpace_fin)).ne'
          (M.cell _).isCompact_closedInterior.measure_lt_top.ne)
  have hstep (i : Fin M.numCells) := h.sum_residualIndicatorSq_le_mul D q (hf i)
    (t := if i ∈ S then κ ^ (d : ℝ)⁻¹ else 1) fun j hj ↦ by
      subst hj
      rw [Affine.Simplex.cellSize_def, Affine.Simplex.cellSize_def]
      split_ifs with hi
      · rw [← Real.mul_rpow (hκ hi) measureReal_nonneg]
        exact Real.rpow_le_rpow measureReal_nonneg (hS j hi) hd
      · rw [one_mul]
        exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono
          (h.closedInterior_subset_parent j)
          (M.cell _).isCompact_closedInterior.measure_lt_top.ne) hd
  rw [← Finset.sum_fiberwise Finset.univ h.parent]
  rw [← Fintype.sum_ite_mem S, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ (hstep i).trans_eq ?_
  split_ifs <;> ring

/-! ### Estimator reduction -/

/-- **Estimator reduction.** For `d ≥ 2`, a degree bound `k`, a shape bound `σ`, a coefficient bound
`Λ`, a marking parameter `θ ≠ 0` and a volume ratio `κ < 1` there are `ϱ ∈ [0, 1)` and `C ≥ 0` with
the following property. Let `M'` be a refinement of `M` whose cells satisfy `h_K ≤ σ ρ_K`, and let
`S` be a set of cells of `M` with the Dörfler property `θ² ∑_i η_i² ≤ ∑_{i ∈ S} η_i²`, such that
every cell of `M'` in a marked cell `K_i` has volume at most `κ |K_i|`. Let the coefficient be the
constant matrix `D_i` on each cell of `M`, with `‖D_i‖ ≤ Λ`, let `f` be square integrable on every
cell, and let `u_h`, `u_h' ∈ H¹(Ω)` be piecewise polynomials on `M` and `M'`, given by families `q`
and `q'`, whose difference has degree at most `k` on every cell of `M'`. Then
`∑_j η'_j(u_h')² ≤ ϱ ∑_i η_i(u_h)² + C ‖∇(u_h' - u_h)‖²_{L²(Ω)}`, where
`η_i(u_h)²` is the squared residual indicator `TauCeti.SimplicialMesh.residualIndicatorSq` of `q`,
and `η'_j` is the indicator on `M'`. -/
theorem exists_estimator_reduction (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) {θ κ : ℝ} (hθ : θ ≠ 0)
    (hκ : κ < 1) :
    ∃ ϱ A : ℝ, 0 ≤ ϱ ∧ ϱ < 1 ∧ 0 ≤ A ∧ ∀ {M M' : SimplicialMesh d} (h : M.IsRefinement M'),
      (∀ j, (M'.cell j).cellDiam ≤ σ * (M'.cell j).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, MemLp f 2 (volume.restrict (M.cell i).closedInterior)) →
      ∀ (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
        (q' : Fin M'.numCells → MvPolynomial (Fin d) ℝ),
        (∀ j, (q' j - q (h.parent j)).totalDegree ≤ k) →
      ∀ uh uh' : W1p volume M'.domainOpens 2,
        (∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
          polynomialEvalₗ (Fin d) (q i)) →
        (∀ j, W1p.value uh' =ᵐ[volume.restrict (M'.cell j).closedInterior]
          polynomialEvalₗ (Fin d) (q' j)) →
      ∀ S : Finset (Fin M.numCells),
        (∀ j, h.parent j ∈ S → volume.real (M'.cell j).closedInterior ≤
          κ * volume.real (M.cell (h.parent j)).closedInterior) →
        θ ^ 2 * ∑ i, M.residualIndicatorSq D q f i ≤ ∑ i ∈ S, M.residualIndicatorSq D q f i →
        ∑ j, M'.residualIndicatorSq (D ∘ h.parent) q' f j ≤
          ϱ * ∑ i, M.residualIndicatorSq D q f i + A * ‖W1p.gradient (uh' - uh)‖ ^ 2 := by
  obtain ⟨A, hA, hpert⟩ := exists_sum_residualIndicatorSq_le_add hd k σ Lam
  -- Refinement gains the factor `1 - l`, and the perturbation with `δ = l` costs `1 + l`.
  set κ₀ := max κ 0
  set l := (1 - κ₀ ^ (d : ℝ)⁻¹) * min (θ ^ 2) 1
  have hκ0 : 0 ≤ κ₀ := le_max_right _ _
  have hκd : κ₀ ^ (d : ℝ)⁻¹ < 1 :=
    Real.rpow_lt_one hκ0 (max_lt hκ one_pos) (inv_pos.2 (by exact_mod_cast NeZero.pos d))
  have hκd0 : 0 ≤ κ₀ ^ (d : ℝ)⁻¹ := Real.rpow_nonneg hκ0 _
  have hm : 0 < min (θ ^ 2) 1 := lt_min (by positivity) one_pos
  have hl0 : 0 < l := mul_pos (sub_pos.2 hκd) hm
  have hl1 : l ≤ 1 :=
    (mul_le_mul (sub_le_self 1 hκd0) (min_le_right _ _) hm.le zero_le_one).trans_eq (one_mul 1)
  refine ⟨(1 + l) * (1 - l), (1 + l⁻¹) * A, by nlinarith, by nlinarith, by positivity, ?_⟩
  intro M M' h hσ D hD f hf q q' hq uh uh' huh huh' S hS hmark
  set H := ∑ i, M.residualIndicatorSq D q f i
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ M.residualIndicatorSq_nonneg D q f i
  have hsub (j : Fin M'.numCells) := h.closedInterior_subset_parent j
  have hred := h.sum_residualIndicatorSq_le (κ := κ₀) (fun j hj ↦ (hS j hj).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg)) D hf q
  have hdiff := hpert M' hσ (D ∘ h.parent) (fun j ↦ hD _) f
    (fun j ↦ (hf (h.parent j)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hsub j) le_rfl))
    (q ∘ h.parent) q' hq l hl0
  have hval (j : Fin M'.numCells) :
      W1p.value (uh' - uh) =ᵐ[volume.restrict (M'.cell j).closedInterior]
        polynomialEvalₗ (Fin d) (q' j - (q ∘ h.parent) j) := by
    filter_upwards [M'.ae_restrict_domainOpens_iff.1 (W1p.value_sub_ae uh' uh) j, huh' j,
      ae_restrict_of_ae_restrict_of_subset (hsub j) (huh _)] with x hx hx' hx''
    rw [hx, Pi.sub_apply, hx', hx'', map_sub, Pi.sub_apply, Function.comp_apply]
  rw [← M'.norm_gradient_sq_eq_sum_of_ae_eq_polynomialEvalₗ hval] at hdiff
  have hmin : min (θ ^ 2) 1 * H ≤ ∑ i ∈ S, M.residualIndicatorSq D q f i :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hH).trans hmark
  have hmarked := mul_le_mul_of_nonneg_left hmin (sub_nonneg.2 hκd.le)
  rw [← mul_assoc] at hmarked
  calc _ ≤ _ := hdiff
    _ ≤ (1 + l) * (H - l * H) + (1 + l⁻¹) * (A * ‖W1p.gradient (uh' - uh)‖ ^ 2) := by
        gcongr
        exact hred.trans (sub_le_sub_left hmarked _)
    _ = _ := by ring

end TauCeti.SimplicialMesh
