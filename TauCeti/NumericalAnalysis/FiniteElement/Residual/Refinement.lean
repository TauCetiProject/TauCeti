/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Refinement
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# The residual error indicators under mesh refinement

Let `u_h` be a piecewise polynomial on a simplicial mesh `M`, and `η_K²` its squared residual error
indicators for the equation `-div (D ∇u) = f` with a cellwise constant coefficient `D`
(`TauCeti.SimplicialMesh.residualIndicatorSq`). Assume that `f` is square integrable on each cell of
`M`; for the estimate on a single cell `K` this is needed on `K` only. On a refinement `M'` of `M`
the same function has indicators `η'_K'²`, computed with the coefficient and the polynomial of the
parent of each cell. Nothing but the weights `|K|^(2/d)` and `|K|^(1/d)` changes in them. The
integrals over the subcells of `K` add up to the integral over `K`. The normal flux does not jump
over the facets inside `K`, and the remaining facets of the subcells subdivide those of `K`, with
the same jumps.

* `TauCeti.SimplicialMesh.IsRefinement.sum_residualIndicatorSq_le_mul`: if the sizes `|K'|^(1/d)` of
  the subcells of `K` are at most `t` times that of `K`, then their squared indicators add up to at
  most `t η_K²`;
* `TauCeti.SimplicialMesh.IsRefinement.sum_residualIndicatorSq_le`: if the subcells of the cells in
  a set `S` have volume at most `κ` times that of their parent, then
  `∑ η'_K'² ≤ ∑ η_K² - (1 - κ^(1/d)) ∑_{K ∈ S} η_K²`.

In an adaptive finite element method `S` is the set of marked cells. If it carries at least a fixed
fraction `θ > 0` of the squared estimator `∑ η_K²`, and the volume ratio `κ` is fixed with
`0 ≤ κ < 1`, then refinement reduces this sum at least by the fixed factor
`1 - θ (1 - κ^(1/d)) < 1`, before the discrete function is recomputed on `M'`. One bisection of
every marked cell gives `κ = 1/2`.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate for an
  adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550; a step in the
  proof of Corollary 4.4, p. 16 of Preprint 009/2007, Institut für Mathematik, Universität Augsburg.
* The proofs are adapted from the unmerged Tau Ceti pull request #72467 by JeWe37.
-/

public section

open MeasureTheory MvPolynomial
open scoped Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] {M M' : SimplicialMesh d}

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

/-- **Refinement of one cell.** If the sizes `|K'|^(1/d)` of the subcells `K'` of the cell `i` are
at most `t` times the size of `i`, then the squared residual indicators of the subcells add up to at
most `t` times the one of `i`, for the same discrete function. The function `f` is assumed square
integrable on the cell `i` only. -/
theorem IsRefinement.sum_residualIndicatorSq_le_mul (h : M.IsRefinement M')
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i : Fin M.numCells}
    (hf : MemLp f 2 (volume.restrict (M.cell i).closedInterior)) {t : ℝ}
    (hsize : ∀ j, h.parent j = i → (M'.cell j).cellSize ≤ t * (M.cell i).cellSize) :
    ∑ j with h.parent j = i, M'.residualIndicatorSq (D ∘ h.parent) (q ∘ h.parent) f j ≤
      t * M.residualIndicatorSq D q f i := by
  set s := (M.cell i).cellSize
  have hle (j : Fin M'.numCells) (hj : h.parent j = i) : (M'.cell j).cellSize ≤ s :=
    Affine.Simplex.cellSize_mono (h.parent_eq_iff.1 hj)
  have hts : 0 ≤ t * s := by
    obtain ⟨j, hj⟩ := h.parent_surjective i
    exact (M'.cell j).cellSize_nonneg.trans (hsize j hj)
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    polynomialEvalₗ (Fin d) (polyDivergence ((D i).map C *ᵥ polyGradient (q i)))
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
      ((M.cell _).cellSize_pow ▸ pow_pos (M.cell _).cellSize_pos d)
  have hstep (i : Fin M.numCells) := h.sum_residualIndicatorSq_le_mul D q (hf i)
    (t := if i ∈ S then κ ^ (d : ℝ)⁻¹ else 1) fun j hj ↦ by
      subst hj
      split_ifs with hi
      · rw [Affine.Simplex.cellSize_def, Affine.Simplex.cellSize_def,
          ← Real.mul_rpow (hκ hi) measureReal_nonneg]
        exact Real.rpow_le_rpow measureReal_nonneg (hS j hi) hd
      · rw [one_mul]
        exact Affine.Simplex.cellSize_mono (h.closedInterior_subset_parent j)
  rw [← Finset.sum_fiberwise Finset.univ h.parent]
  rw [← Fintype.sum_ite_mem S, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ (hstep i).trans_eq ?_
  split_ifs <;> ring

end TauCeti.SimplicialMesh
