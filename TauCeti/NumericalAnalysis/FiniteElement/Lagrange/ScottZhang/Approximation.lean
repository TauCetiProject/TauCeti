/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.CellSeminorm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Approximation by Scott–Zhang interpolation

On a mesh of `ℝᵈ`, `d = n + 1`, with connected stars and cells satisfying `h_K ≤ σ ρ_K`, let `I` be
Scott–Zhang interpolation of positive degree `k` on `W^{1,p}`, `1 ≤ p < ∞`. This file proves its
approximation estimates for `u ∈ W^{s+1,p}`, `s ≤ k`, with constants depending only on `d`, `k`,
`p`, `σ` and, in the first item, `s`:

* on one cell, when only the cells meeting `K` are assumed to satisfy the shape bound
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_of_isScottZhangNodeFunctional`),
  `‖u - I u‖_{Lᵖ(K)} + h_K ‖∇(u - I u)‖_{Lᵖ(K)} ≤
    C ∑_{K' ∩ K ≠ ∅} (h_K / h_K')^(d/p) h_K'^(s+1) |u|_{s+1,p,K'}`,
  and for `d ≥ 2`, where neighbouring cells have comparable diameters
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow`), the
  bound `C h_K^(s+1) ∑_{K' ∩ K ≠ ∅} |u|_{s+1,p,K'}`;
* on one cell, for all `s ≤ k` at once and with a variant local to the cell in dimension one
  (`TauCeti.SimplicialMesh.exists_norm_value_sub_le_and_norm_gradient_sub_le`),
  `‖u - I u‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^(s+1) |u|_{s+1,p,K'}` and
  `‖∇(u - I u)‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} h_K'^s |u|_{s+1,p,K'}` if `d ≥ 2`, and in dimension one
  the same estimates with only the term `K' = K` in the sums;
* summed over the mesh
  (`TauCeti.SimplicialMesh.exists_sum_rpow_le_of_isScottZhangNodeFunctional`),
  `∑_K ‖u - I u‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
  `∑_K ‖∇(u - I u)‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`;
* on one cell for `u ∈ W^{1,p}`, with the error divided by the diameter of the cell
  (`TauCeti.SimplicialMesh.exists_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_le`),
  `h_K⁻¹ ‖u - I u‖_{Lᵖ(K)} + ‖∇(u - I u)‖_{Lᵖ(K)} ≤ C ∑_{K' ∩ K ≠ ∅} ‖∇u‖_{Lᵖ(K')}`, and summed over
  the mesh
  (`TauCeti.SimplicialMesh.exists_sum_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_rpow_le`),
  `∑_K (h_K⁻¹ ‖u - I u‖_{Lᵖ(K)} + ‖∇(u - I u)‖_{Lᵖ(K)})^p ≤ (C ‖∇u‖_{Lᵖ})^p`.

Like the local estimates, the summed ones are stated for every Lagrange function whose nodal values
are Scott–Zhang moments of `u`, so they can be combined with the other estimates of
`ScottZhang/Stability.lean` and `ScottZhang/Infinity.lean` for the same functionals.
`TauCeti.SimplicialMesh.exists_scottZhang` gives them for a bounded projection onto the Lagrange
space that preserves `W₀^{1,p}`.

Unlike nodal interpolation, `I` needs no point values of `u`, so the estimates hold whatever the
dimension. With Céa's lemma they give convergence rates of the finite element method.

## Proof

The textbook proof approximates `u` by one polynomial on the whole patch of cells meeting `K`, which
needs a Bramble–Hilbert lemma on patches. Here each cell `K'` has its own polynomial `q_{K'}` from
the Bramble–Hilbert lemma on `K'`. The two polynomials on cells sharing a facet are compared at a
point `a` of the facet: `q(a)` is the integral over the facet of `q` against a reproducing weight,
and the traces of `u` from the two sides agree, so `q_K(a) - q_{K'}(a)` is a moment of the traces of
`u - q_K` and `u - q_{K'}`. The nodal functional `L_a` reproduces polynomials, which bounds
`L_a u - q_{K₀}(a)` for its own cell `K₀`, and walking through the star of `a` across shared facets
from `K₀` to `K` bounds `L_a u - q_K(a)`. These are the nodal values of `I u - q_K` on `K`.

This comparison across facets, chained through a face-connected star, is the argument by which
Veeser bounds the error of a Scott–Zhang type interpolant in the `H¹` seminorm by the best errors
on the single cells.

In dimension one the diameters of neighbouring cells need not be comparable, but there `L_a` may be
taken from the cell `K` itself, so no other cell enters. If `a` is an endpoint of `K`, then `L_a u`
is the value at `a` of the trace of `u`, which is the same from every cell containing `a`. If `a` is
interior to `K`, then `L_a` is a moment over `K`, the only cell containing `a`.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 4.8, (4.8.7)–(4.8.16).
* A. Veeser, *Approximating gradients with continuous piecewise polynomial functions*, Found.
  Comput. Math. 16 (2016), 723–750, Section 3.
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : SimplicialMesh (n + 1)}

/-! ### Estimates at one node -/

/-- **Neighbouring polynomials at a node.** If the polynomials `q` and `r` approximate `u` on two
shape-regular cells sharing a facet, their values at a point of that facet differ by at most the
two scaled errors. The value of each is its moment against a reproducing weight on the facet, and
the traces of `u` from the two sides agree. -/
private theorem exists_abs_sub_le_of_neighborFacet_eq_some (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {i j : Fin M.numCells} {a b : Fin (n + 2)},
      M.neighborFacet i a = some (j, b) → (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball →
      ∀ (u : W1p volume M.domainOpens p) (q r : polynomialsDegLE (Fin (n + 1)) k),
      ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior, |q.val x - r.val x| ≤
        C * ((M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellSeminorm i (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val) +
          (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellSeminorm j (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val)) := by
  obtain ⟨C, hC, hmoment⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  refine ⟨C, hC, fun M i j a b hab hi hj u q r x hx ↦ ?_⟩
  obtain ⟨g, hg, T, hT, hrep, -⟩ := (M.cell i).exists_polynomial_facet_moment_functional
    (μ := volume) finrank_euclideanSpace_fin hp a k hx
  have hFF := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hab
  have hint (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hf : f ∈ polynomialsDegLE (Fin (n + 1)) k) :
      ∫ y in ((M.cell i).faceOpposite a).closedInterior, g y * f y ∂μHE[n] = f x := by
    have hv := M.value_restrictL_lagrangeOfPolynomial_ae (p := p) ⟨f, hf⟩ i
    rw [← hrep f hf _ hv, hT]
    exact integral_congr_ae ((M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin
      hp a (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn hv).symm.mul_left
  -- The moments of the two errors, taken from the respective cells.
  have h₁ : |T (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val))| ≤
      C * (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
        M.cellSeminorm i (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val) := by
    rw [hT, cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply]
    exact hmoment _ hi a hx hg hint _
  have h₂ : |T (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val))| ≤
      C * (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
        M.cellSeminorm j (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val) := by
    rw [hT, M.setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some hp hab, cellSeminorm_apply,
      Affine.Simplex.cellSeminorm_apply]
    exact hmoment _ hj b (hFF ▸ hx) hg (hFF ▸ hint) _
  -- Their difference is the moment of `r - q`.
  have h₃ :
      T (W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val)) -
        T (W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val)) =
        q.val x - r.val x := by
    have hqr : (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val -
        (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k r)).val =
        (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q - r))).val := by
      simp only [map_sub, Submodule.coe_sub]
    rw [← map_sub, ← map_sub, sub_sub_sub_cancel_left, hqr]
    exact hrep _ (q - r).property _ (M.value_restrictL_lagrangeOfPolynomial_ae (q - r) i)
  rw [← h₃]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  ring

/-- **A nodal functional against an approximating polynomial.** The Scott–Zhang functional at `a`
reproduces polynomials, so on its cell `L u - q(a) = L (u - q)` is bounded by the scaled error. -/
private theorem exists_abs_apply_sub_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {a : M.globalNodes k}
      {L : StrongDual ℝ (W1p volume M.domainOpens p)}, M.IsScottZhangNodeFunctional hp a L →
      ∃ i₀, a.val ∈ (M.cell i₀).closedInterior ∧ ∀ i, a.val ∈ (M.cell i).closedInterior →
        i = i₀ ∨ n = 0 → (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
        ∀ (u : W1p volume M.domainOpens p) (q : polynomialsDegLE (Fin (n + 1)) k),
          |L u - q.val a| ≤ C * ((M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellSeminorm i (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val)) := by
  obtain ⟨C, hC, hnode⟩ := exists_abs_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  refine ⟨C, hC, fun M a L hL ↦ ?_⟩
  obtain ⟨i₀, ha₀, hi₀⟩ := hnode M hL
  refine ⟨i₀, ha₀, fun i ha hi hσ u q ↦ ?_⟩
  have hq : L ((M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val) = q.val a :=
    (hL.apply_eq_of_value_ae_eq _ (M.value_lagrangeEquivW1p_ae _)).trans
      (M.eqOn_lagrangeOfPolynomial k q (M.closedInterior_subset_domain i ha))
  rw [← hq, ← map_sub, ← mul_assoc, cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply]
  exact hi₀ i ha hi hσ _

open scoped Classical in
/-- **Chaining through the star of a node.** Let polynomials `q j` be chosen on the cells. At a
node `a` of the cell `i`, the Scott–Zhang functional differs from `q i` by at most the scaled
errors of the `q j` on the cells meeting `i`; in dimension one the cell `i` alone suffices. Only
the cells meeting `i` need to satisfy the shape bound. -/
private theorem exists_abs_apply_sub_le_sum (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
      M.IsScottZhangNodeFunctional hp a L → ∀ (u : W1p volume M.domainOpens p)
      (q : Fin M.numCells → polynomialsDegLE (Fin (n + 1)) k),
      ∀ i, (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
      a.val ∈ (M.cell i).closedInterior → |L u - (q i).val a| ≤
        C * ∑ j with (j = i ∨ n ≠ 0) ∧
            ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
            M.cellSeminorm j
              (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q j))).val) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_apply_sub_le (n := n) hp k σ
  obtain ⟨C₂, hC₂, hjump⟩ := exists_abs_sub_le_of_neighborFacet_eq_some (n := n) hp k σ
  refine ⟨C₁ + 2 * C₂, by positivity, fun M hM a L hL u q i hσ ha ↦ ?_⟩
  obtain ⟨i₀, ha₀, hi₀⟩ := hnode M hL
  set X : Fin M.numCells → ℝ := fun j ↦ (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
    M.cellSeminorm j (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q j))).val)
  have hX (j : Fin M.numCells) : 0 ≤ X j :=
    mul_nonneg (Real.rpow_nonneg (M.cell j).cellDiam_nonneg _) (apply_nonneg _ _)
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  obtain hn | hn := eq_or_ne n 0
  · -- In dimension one, the nodal bound holds on the cell `i` itself.
    have hiS : X i ≤ ∑ j ∈ S, X j := Finset.single_le_sum (fun j _ ↦ hX j)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl, a.val, ha, ha⟩)
    refine (hi₀ i ha (.inr hn) (hσ i ⟨a, ha, ha⟩) u (q i)).trans ?_
    exact mul_le_mul (by linarith) hiS (hX i) (by positivity)
  · -- Otherwise chain from the cell `i₀` of the functional to `i` through cells containing `a`.
    have hchain := hM.dist_le_two_mul_sum (x := a.val) (f := fun j ↦ (q j).val a)
      (w := fun j ↦ C₂ * X j) (fun j ↦ mul_nonneg hC₂ (hX j)) (fun b c hbc hb hc ↦ by
        obtain ⟨b', c', h⟩ := M.sharesFacet_iff_exists_neighborFacet_eq_some.1 hbc
        rw [Real.dist_eq, ← mul_add]
        exact hjump M h (hσ b ⟨a, ha, hb⟩) (hσ c ⟨a, ha, hc⟩) u (q b) (q c) a
          (M.closedInterior_inter_eq_of_neighborFacet_eq_some h ▸ ⟨hb, hc⟩)) ha₀ ha
    have hsub : ∑ j with a.val ∈ (M.cell j).closedInterior, X j ≤ ∑ j ∈ S, X j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, .inr hn, a.val, ha, (Finset.mem_filter.1 hj).2⟩) fun j _ _ ↦ hX j
    have hi₀S : X i₀ ≤ ∑ j ∈ S, X j := Finset.single_le_sum (fun j _ ↦ hX j)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr hn, a.val, ha, ha₀⟩)
    rw [Real.dist_eq, ← Finset.mul_sum] at hchain
    have h₁ := mul_le_mul_of_nonneg_left hsub hC₂
    have h₂ := mul_le_mul_of_nonneg_left hi₀S hC₁
    have h₃ := hi₀ i₀ ha₀ (.inl rfl) (hσ i₀ ⟨a, ha, ha₀⟩) u (q i₀)
    have h₄ := abs_sub_le (L u) ((q i₀).val a) ((q i).val a)
    linarith

/-! ### Estimates on one cell -/

open scoped Classical in
/-- The scaled interpolation error on a cell is bounded by the scaled errors of any polynomials
chosen on the cells meeting it, weighted by powers of the ratios of the diameters. Only the cells
meeting the given one need to satisfy the shape bound. -/
private theorem exists_cellSeminorm_sub_le_sum (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
      ∀ (q : Fin M.numCells → polynomialsDegLE (Fin (n + 1)) k) (i : Fin M.numCells),
      (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        M.cellSeminorm i (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p)) ≤
          C * ∑ j with (j = i ∨ n ≠ 0) ∧
              ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ ((n + 1) * (1 / p).toReal) *
              M.cellSeminorm j
                (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q j))).val) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_apply_sub_le_sum (n := n) hp k σ
  obtain ⟨C₂, hC₂, hpoly⟩ := exists_cellSeminorm_lagrangeEquivW1p_le (d := n + 1) (p := p) hk σ
  set e : ℝ := (n + 1) * (1 / p).toReal with he
  refine ⟨1 + C₂ * C₁, by positivity, fun M hM L hL u v hv q i hσ ↦ ?_⟩
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  set Y : Fin M.numCells → ℝ := fun j ↦
    M.cellSeminorm j (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q j))).val)
  have hY (j : Fin M.numCells) : 0 ≤ ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ e * Y j :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (M.cell i).cellDiam_nonneg
      (M.cell j).cellDiam_nonneg) _) (apply_nonneg _ _)
  have hii := M.nonempty_closedInterior_inter_self i
  have hiS : Y i ≤ ∑ j ∈ S, ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ e * Y j := by
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun j _ ↦ hY j)
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, .inl rfl, hii⟩))
    rw [div_self (M.cell i).cellDiam_pos.ne', Real.one_rpow, one_mul]
  -- On the cell `i`, `v - q i` is a Lagrange function with small nodal values.
  have h := hpoly M i (hσ i hii) (v - M.lagrangeOfPolynomial k (q i)) fun x hx ha ↦ by
    rw [Submodule.coe_sub, Pi.sub_apply, hv ⟨x, hx⟩,
      M.eqOn_lagrangeOfPolynomial k (q i) (M.closedInterior_subset_domain i ha)]
    exact hnode M hM (hL ⟨x, hx⟩) u q i hσ ha
  rw [show ((n + 1 : ℕ) : ℝ) / p.toReal = e by
    rw [he, ENNReal.toReal_div, ENNReal.toReal_one]; push_cast; ring] at h
  have hsub : (M.lagrangeEquivW1p k p (v - M.lagrangeOfPolynomial k (q i))).val =
      (M.lagrangeEquivW1p k p v).val -
        (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q i))).val := by
    simp only [map_sub, Submodule.coe_sub]
  rw [hsub, mul_assoc C₂, mul_left_comm _ C₁, ← mul_assoc C₂, Finset.mul_sum] at h
  -- The powers of the diameters combine to those of the ratios.
  have hsum : ∑ j ∈ S, (M.cell i).cellDiam ^ e * ((M.cell j).cellDiam ^ (-e) * Y j) =
      ∑ j ∈ S, ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ e * Y j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.rpow_neg (M.cell j).cellDiam_nonneg, ← div_eq_mul_inv,
        ← Real.div_rpow (M.cell i).cellDiam_nonneg (M.cell j).cellDiam_nonneg]
  rw [hsum] at h
  have htri := map_sub_le_add (M.cellSeminorm i)
    (u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q i))).val)
    ((M.lagrangeEquivW1p k p v).val - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k (q i))).val)
  rw [sub_sub_sub_cancel_right] at htri
  refine htri.trans ((add_le_add hiS h).trans_eq ?_)
  ring

open scoped Classical in
/-- **Local approximation by Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k`, `s ≤ k` and `σ`
be given and `d = n + 1`. There is `C ≥ 0` with the following property. Let `L_a` be Scott–Zhang
moment functionals at the global nodes of a mesh of `ℝᵈ` with connected stars,
`u ∈ W^{s+1,p}` and `v` the Lagrange function of degree `k` with nodal values `v(a) = L_a u`.
(When `L` is the family returned by `TauCeti.SimplicialMesh.exists_scottZhangProjection` together
with its projection `I`, the Sobolev version of `v` is `I u`.) On every cell `K` such that all
cells meeting `K` satisfy `h ≤ σ ρ`, `‖u - v‖_{Lᵖ(K)} + h_K ‖∇(u - v)‖_{Lᵖ(K)}` is at most `C`
times the sum over the cells `K'` meeting `K` of `(h_K / h_K') ^ (d/p) h_K' ^ (s+1) |u|_{s+1,p,K'}`.
-/
theorem exists_norm_value_sub_add_mul_norm_gradient_sub_le_of_isScottZhangNodeFunctional
    (hp : p ≠ ⊤) (hk : 0 < k) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) →
      ∀ i : Fin M.numCells,
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ ((n + 1) * (1 / p).toReal) *
              (M.cell j).cellDiam ^ (s + 1) *
                Wkp.seminorm (s + 1) (s + 1) le_rfl
                  (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) := by
  obtain ⟨C₁, hC₁, hBH⟩ := exists_cellSeminorm_firstOrder_sub_le (d := n + 1) (p := p) k σ
  obtain ⟨C₂, hC₂, hcell⟩ := exists_cellSeminorm_sub_le_sum (n := n) hp hk σ
  refine ⟨C₂ * C₁, by positivity, fun M hM L hL u v hv i hσ ↦ ?_⟩
  intro _
  -- Bramble–Hilbert polynomials of `u` on the cells meeting `K`, and arbitrary ones on the others.
  have hex (j : Fin M.numCells) : ∃ q : polynomialsDegLE (Fin (n + 1)) k,
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        M.cellSeminorm j
            (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p (M.lagrangeOfPolynomial k q)).val) ≤
          C₁ * ((M.cell j).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
            (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)) := by
    by_cases hj : ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
    · obtain ⟨q, hq⟩ := hBH s hs M j (hσ j hj) u
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose q hq using hex
  have h := hcell M hM L hL _ v hv q i hσ
  rw [cellSeminorm_apply, Affine.Simplex.cellSeminorm_apply] at h
  have hr (j : Fin M.numCells) :
      0 ≤ ((M.cell i).cellDiam / (M.cell j).cellDiam) ^ ((n + 1) * (1 / p).toReal) :=
    Real.rpow_nonneg (div_nonneg (M.cell i).cellDiam_nonneg (M.cell j).cellDiam_nonneg) _
  refine h.trans ?_
  rw [mul_assoc, Finset.mul_sum (a := C₁)]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j hj ↦
    (mul_le_mul_of_nonneg_left (hq j (Finset.mem_filter.1 hj).2.2) (hr j)).trans_eq
      (by ring)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩)
        fun j _ _ ↦ ?_)) hC₂
  exact mul_nonneg hC₁ (mul_nonneg (mul_nonneg (hr j) (pow_nonneg (M.cell j).cellDiam_nonneg _))
    (apply_nonneg _ _))

open scoped Classical in
/-- **Local approximation by Scott–Zhang interpolation in dimension at least two.** Let
`1 ≤ p < ∞`, `0 < k`, `s ≤ k` and `σ` be given and `d = n + 1 ≥ 2`. There is `C ≥ 0` such that on
every mesh of `ℝᵈ` with connected stars whose cells satisfy `h ≤ σ ρ`, if `L_a` are Scott–Zhang
moment functionals at the global nodes, `u ∈ W^{s+1,p}` and `v` is the Lagrange function of degree
`k` with `v(a) = L_a u`, then on every cell `K`,
`‖u - v‖_{Lᵖ(K)} + h_K ‖∇(u - v)‖_{Lᵖ(K)} ≤ C h_K ^ (s+1) ∑_{K' ∩ K ≠ ∅} |u|_{s+1,p,K'}`.
The ratios of diameters in
`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_of_isScottZhangNodeFunctional`
are bounded since neighbouring cells have comparable diameters. -/
theorem exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow (hn : 1 ≤ n)
    (hp : p ≠ ⊤) (hk : 0 < k) (hs : s ≤ k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) →
      ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * (M.cell i).cellDiam ^ (s + 1) *
            ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              Wkp.seminorm (s + 1) (s + 1) le_rfl
                (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) := by
  obtain ⟨C, hC, happrox⟩ :=
    exists_norm_value_sub_add_mul_norm_gradient_sub_le_of_isScottZhangNodeFunctional
      (n := n) hp hk hs σ
  set e : ℝ := (n + 1) * (1 / p).toReal
  -- Neighbouring cells have comparable diameters.
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := n + 1) σ
  refine ⟨C * κ ^ e * κ ^ (s + 1), by positivity, fun M hσ hM L hL u v hv i ↦ ?_⟩
  refine (happrox M hM L hL u v hv i fun j _ ↦ hσ j).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hij := (Finset.mem_filter.1 hj).right
  have hh := (M.cell i).cellDiam_nonneg
  have hhj := (M.cell j).cellDiam_nonneg
  have hratio : (M.cell i).cellDiam / (M.cell j).cellDiam ≤ κ :=
    (div_le_iff₀ (M.cell j).cellDiam_pos).2 (hcmp M hσ hM (.inr (by omega)) hij)
  have hpow : (M.cell j).cellDiam ^ (s + 1) ≤ κ ^ (s + 1) * (M.cell i).cellDiam ^ (s + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hhj (hcmp M hσ hM (.inr (by omega)) (by rwa [inter_comm])) _
  calc _ ≤ C * (κ ^ e * (κ ^ (s + 1) * (M.cell i).cellDiam ^ (s + 1)) *
        Wkp.seminorm (s + 1) (s + 1) le_rfl
          (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)) := by
        gcongr
    _ = _ := by ring

open scoped Classical in
/-- **Local approximation by Scott–Zhang interpolation on shape-regular meshes.** Let `1 ≤ p < ∞`,
`0 < k` and `σ` be given. There is `C ≥ 0` such that on every mesh with connected stars whose cells
satisfy `h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals at the global nodes, `s ≤ k`,
`u ∈ W^{s+1,p}` and `v` is the Lagrange function of degree `k` with `v(a) = L_a u`, then on every
cell `K`

`‖u - v‖_{Lᵖ(K)} ≤ C ∑_{K'} h_K'^(s+1) |u|_{s+1,p,K'}` and
`‖∇(u - v)‖_{Lᵖ(K)} ≤ C ∑_{K'} h_K'^s |u|_{s+1,p,K'}`.

In dimension `n + 1 ≥ 2` the sums are over the cells `K'` meeting `K`. In dimension one, where
neighbouring cells need not have comparable diameters, they consist of the cell `K` alone. -/
theorem exists_norm_value_sub_le_and_norm_gradient_sub_le
    (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ s ≤ k, ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) → ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        let E (j : Fin M.numCells) : ℝ := Wkp.seminorm (s + 1) (s + 1) le_rfl
          (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)
        ‖W1p.value w‖ ≤
            C * ∑ j with (j = i ∨ n ≠ 0) ∧
                ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              (M.cell j).cellDiam ^ (s + 1) * E j ∧
          ‖W1p.gradient w‖ ≤
            C * ∑ j with (j = i ∨ n ≠ 0) ∧
                ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              (M.cell j).cellDiam ^ s * E j := by
  obtain ⟨C₁, hC₁, hBH⟩ := exists_cellSeminorm_firstOrder_sub_le (d := n + 1) (p := p) k σ
  obtain ⟨C₂, hC₂, hcell⟩ := exists_cellSeminorm_sub_le_sum (n := n) hp hk σ
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := n + 1) σ
  set e : ℝ := (n + 1) * (1 / p).toReal
  set D : ℝ := C₂ * (κ ^ e * C₁)
  refine ⟨D * κ, by positivity, fun M hσ hM L hL s hs u v hv i ↦ ?_⟩
  intro w E
  choose q hq using fun j ↦ hBH s hs M j (hσ j) u
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  have hE (j : Fin M.numCells) (m : ℕ) : 0 ≤ (M.cell j).cellDiam ^ m * E j :=
    mul_nonneg (pow_nonneg (M.cell j).cellDiam_nonneg _) (apply_nonneg _ _)
  have hmain : (M.cell i).cellSeminorm w ≤
      D * ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j := by
    rw [← cellSeminorm_apply]
    refine (hcell M hM L hL _ v hv q i fun j _ ↦ hσ j).trans ?_
    rw [mul_assoc, Finset.mul_sum (a := κ ^ e * C₁)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hC₂
    obtain ⟨-, hj, hij⟩ := Finset.mem_filter.1 hj
    rw [mul_assoc (κ ^ e)]
    -- The ratios of the diameters are bounded.
    exact mul_le_mul (Real.rpow_le_rpow (div_nonneg (M.cell i).cellDiam_nonneg
      (M.cell j).cellDiam_nonneg) ((div_le_iff₀ (M.cell j).cellDiam_pos).2
        (hcmp M hσ hM (hj.imp Eq.symm (by omega)) hij)) (by positivity)) (hq j)
      (apply_nonneg _ _) (by positivity)
  constructor
  · calc ‖W1p.value w‖ ≤ _ := (M.cell i).norm_value_le_cellSeminorm w
      _ ≤ D * ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j := hmain
      _ ≤ D * κ * ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hκ)
            (Finset.sum_nonneg fun j _ ↦ hE j _)
  · -- One diameter is traded for that of the cell `i`.
    have hle : ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j ≤
        κ * (M.cell i).cellDiam * ∑ j ∈ S, (M.cell j).cellDiam ^ s * E j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨-, hj, hij⟩ := Finset.mem_filter.1 hj
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hcmp M hσ hM (hj.imp_right (by omega)) (inter_comm _ _ ▸ hij)) (hE j s)
    refine le_of_mul_le_mul_left ?_ (M.cell i).cellDiam_pos
    calc (M.cell i).cellDiam * ‖W1p.gradient w‖
        ≤ _ := (M.cell i).cellDiam_mul_norm_gradient_le_cellSeminorm w
      _ ≤ D * ∑ j ∈ S, (M.cell j).cellDiam ^ (s + 1) * E j := hmain
      _ ≤ D * (κ * (M.cell i).cellDiam * ∑ j ∈ S, (M.cell j).cellDiam ^ s * E j) := by
          gcongr
      _ = _ := by ring

open scoped Classical in
/-- **Local first-order stability of Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k` and `σ`
be given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy
`h ≤ σ ρ`, if `L_a` are Scott–Zhang moment functionals at the global nodes, `u ∈ W^{1,p}` and `v` is
the Lagrange function of degree `k` with `v(a) = L_a u`, then on every cell `K`
`h_K⁻¹ ‖u - v‖_{Lᵖ(K)} + ‖∇(u - v)‖_{Lᵖ(K)} ≤ C ∑_{K'} ‖∇u‖_{Lᵖ(K')}`,
where `K'` runs over the cells meeting `K`. -/
theorem exists_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_le
    (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) → ∀ i : Fin M.numCells,
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        (M.cell i).cellDiam⁻¹ * ‖W1p.value w‖ + ‖W1p.gradient w‖ ≤
          C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖ := by
  obtain ⟨C, hC, hloc⟩ := exists_norm_value_sub_le_and_norm_gradient_sub_le (n := n) hp hk σ
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := n + 1) σ
  refine ⟨C * (κ + 1), by positivity, fun M hσ hM L hL u v hv i ↦ ?_⟩
  set E : Fin M.numCells → ℝ := fun j ↦
    ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j) u)‖
  have hE (j : Fin M.numCells) : 0 ≤ E j := norm_nonneg _
  -- For `s = 0` the seminorm in the local estimate is the norm of the gradient.
  have hu : Wkp.firstOrder 0 u = u := Wkp.firstOrder_zero u
  have hEu (j : Fin M.numCells) : Wkp.seminorm 1 1 le_rfl
      (Wkp.restrictL (M.cellOpen_le_domainOpens j) 1 u) = E j :=
    (Wkp.seminorm_one_apply 0 le_rfl _).trans <| congrArg (‖W1p.gradient ·‖) <|
      (Wkp.firstOrder_restrictL _ 0 u).trans (congrArg _ hu)
  obtain ⟨h₁, h₂⟩ := hloc M hσ hM L hL 0 (Nat.zero_le k) u v (hu.symm ▸ hv) i
  simp only [zero_add, pow_one, pow_zero, one_mul, hu, hEu] at h₁ h₂
  set S := Finset.univ.filter fun j ↦ (j = i ∨ n ≠ 0) ∧
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  -- One diameter is traded for that of the cell `i`.
  have hle : ∑ j ∈ S, (M.cell j).cellDiam * E j ≤ κ * (M.cell i).cellDiam * ∑ j ∈ S, E j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨-, hj, hij⟩ := Finset.mem_filter.1 hj
    exact mul_le_mul_of_nonneg_right
      (hcmp M hσ hM (hj.imp_right (by omega)) (inter_comm _ _ ▸ hij)) (hE j)
  have hi := (M.cell i).cellDiam_pos
  calc _ ≤ (M.cell i).cellDiam⁻¹ * (C * (κ * (M.cell i).cellDiam * ∑ j ∈ S, E j)) +
        C * ∑ j ∈ S, E j :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hle hC))
          (inv_nonneg.2 hi.le)) h₂
    _ = C * (κ + 1) * ∑ j ∈ S, E j := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩)
        fun j _ _ ↦ hE j) (by positivity)

/-! ### The global estimate -/

/-- **Global approximation by Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k` and `σ` be
given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy `h ≤ σ ρ`,
if `L_a` are Scott–Zhang moment functionals at the global nodes, `s ≤ k`, `u ∈ W^{s+1,p}` and `v` is
the Lagrange function of degree `k` with `v(a) = L_a u`, then
`∑_K ‖u - v‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
`∑_K ‖∇(u - v)‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`. -/
theorem exists_sum_rpow_le_of_isScottZhangNodeFunctional (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ s ≤ k, ∀ (u : Wkp volume M.domainOpens p (s + 1)) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a (Wkp.firstOrder s u)) →
        let w (i : Fin M.numCells) := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder s u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        ∑ i, ‖W1p.value (w i)‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal ∧
          ∑ i, ‖W1p.gradient (w i)‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal := by
  classical
  obtain ⟨C, hC, hloc⟩ :=
    exists_norm_value_sub_le_and_norm_gradient_sub_le (n := n) hp hk σ
  have hr : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
  set N : ℕ := (n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊
  refine ⟨C ^ p.toReal * ((N : ℝ) ^ (p.toReal - 1) * N), by positivity,
    fun M hσ hM L hL s hs u v hv ↦ ?_⟩
  have h := hloc M hσ hM L hL s hs u v hv
  have hE (m : ℕ) (j : Fin M.numCells) : 0 ≤ (M.cell j).cellDiam ^ m *
      Wkp.seminorm (s + 1) (s + 1) le_rfl
        (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) :=
    mul_nonneg (pow_nonneg (M.cell j).cellDiam_nonneg _) (apply_nonneg _ _)
  -- The local estimates are weakened to sums over all cells meeting `i`, also in dimension one.
  have hsub (m : ℕ) (i : Fin M.numCells) := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (s := {j | (j = i ∨ n ≠ 0) ∧
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty})
      (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.2⟩)
      fun j _ _ ↦ hE m j) hC
  exact ⟨M.sum_rpow_le_of_le_sum_inter_nonempty hσ (fun _ ↦ norm_nonneg _) (hE _) hr
      fun i ↦ (h i).1.trans (hsub _ i),
    M.sum_rpow_le_of_le_sum_inter_nonempty hσ (fun _ ↦ norm_nonneg _) (hE _) hr
      fun i ↦ (h i).2.trans (hsub _ i)⟩

/-- **First-order stability of Scott–Zhang interpolation.** Let `1 ≤ p < ∞`, `0 < k` and `σ` be
given. There is `C ≥ 0` such that on every mesh with connected stars whose cells satisfy `h ≤ σ ρ`,
if `L_a` are Scott–Zhang moment functionals at the global nodes, `u ∈ W^{1,p}` and `v` is the
Lagrange function of degree `k` with `v(a) = L_a u`, then
`∑_K (h_K⁻¹ ‖u - v‖_{Lᵖ(K)} + ‖∇(u - v)‖_{Lᵖ(K)})^p ≤ (C ‖∇u‖_{Lᵖ})^p`. The error is divided by the
diameter of its own cell, so the bound is useful on meshes that are not quasi-uniform. -/
theorem exists_sum_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_rpow_le
    (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
        let w (i : Fin M.numCells) := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        ∑ i, ((M.cell i).cellDiam⁻¹ * ‖W1p.value (w i)‖ + ‖W1p.gradient (w i)‖) ^ p.toReal ≤
          (C * ‖W1p.gradient u‖) ^ p.toReal := by
  obtain ⟨C, hC, hloc⟩ :=
    exists_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_le (n := n) hp hk σ
  have hr : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp Fact.out
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set N : ℕ := (n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊
  have hA : 0 ≤ (N : ℝ) ^ (p.toReal - 1) * N := by positivity
  refine ⟨C * ((N : ℝ) ^ (p.toReal - 1) * N) ^ p.toReal⁻¹, by positivity,
    fun M hσ hM L hL u v hv ↦ ?_⟩
  refine (M.sum_rpow_le_of_le_sum_inter_nonempty hσ (fun i ↦ add_nonneg (mul_nonneg
    (inv_nonneg.2 (M.cell i).cellDiam_nonneg) (norm_nonneg _)) (norm_nonneg _))
    (fun _ ↦ norm_nonneg _) hr (hloc M hσ hM L hL u v hv)).trans_eq ?_
  rw [← M.norm_rpow_eq_sum_of_ae_eq hp₀ hp (W1p.gradient u) _
    fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow hC (Real.rpow_nonneg hA _),
    Real.rpow_inv_rpow hA (zero_lt_one.trans_le hr).ne']

/-- **Existence and approximation properties of Scott–Zhang interpolation.** Let `1 ≤ p < ∞`,
`0 < k` and `σ` be given. There is `C ≥ 0` such that every mesh with connected stars whose cells
satisfy `h ≤ σ ρ` has a bounded linear operator `I` on `W^{1,p}` of its open domain with these
properties:

* `I u` belongs to the Lagrange space of degree `k`, and `I` is the identity on that space;
* `I` maps `W₀^{1,p}` to itself;
* for every `s ≤ k` and `u ∈ W^{s+1,p}`,
  `∑_K ‖u - I u‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^(s+1) |u|_{s+1,p,K})^p` and
  `∑_K ‖∇(u - I u)‖_{Lᵖ(K)}^p ≤ C ∑_K (h_K^s |u|_{s+1,p,K})^p`;
* for every `u ∈ W^{1,p}`,
  `∑_K (h_K⁻¹ ‖u - I u‖_{Lᵖ(K)} + ‖∇(u - I u)‖_{Lᵖ(K)})^p ≤ (C ‖∇u‖_{Lᵖ})^p`.

One operator serves all smoothness orders `s ≤ k`, and `C` depends only on `n`, `k`, `p` and `σ`.
No continuity of `u` is needed, in contrast to nodal interpolation. -/
theorem exists_scottZhang (hp : p ≠ ⊤) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ I : W1p volume M.domainOpens p →L[ℝ] W1p volume M.domainOpens p,
        (∀ u, I u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p) ∧
        (∀ v ∈ M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
        (∀ u ∈ w1p0Submodule volume M.domainOpens p,
          I u ∈ w1p0Submodule volume M.domainOpens p) ∧
        (∀ s ≤ k, ∀ u : Wkp volume M.domainOpens p (s + 1),
          ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (Wkp.firstOrder s u - I (Wkp.firstOrder s u)))‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal ∧
          ∑ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (Wkp.firstOrder s u - I (Wkp.firstOrder s u)))‖ ^ p.toReal ≤
            C * ∑ i, ((M.cell i).cellDiam ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u)) ^ p.toReal) ∧
        ∀ u, ∑ i, ((M.cell i).cellDiam⁻¹ *
              ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - I u))‖ +
            ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u - I u))‖) ^ p.toReal ≤
          (C * ‖W1p.gradient u‖) ^ p.toReal := by
  obtain ⟨C₁, hC₁, happrox⟩ :=
    exists_sum_rpow_le_of_isScottZhangNodeFunctional (n := n) hp hk σ
  obtain ⟨C₂, hC₂, hstab⟩ :=
    exists_sum_inv_cellDiam_mul_norm_value_sub_add_norm_gradient_sub_rpow_le (n := n) hp hk σ
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun M hσ hM ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, hproj, -, hzero⟩ := M.exists_scottZhangProjection (p := p) hk hp
  refine ⟨(M.lagrangeSubmoduleW1p k M.domainOpens p).subtypeL ∘L I, fun u ↦ (I u).property,
    fun v hv ↦ congrArg Subtype.val (hproj ⟨v, hv⟩), fun u hu ↦ (hzero u hu).2, fun s hs u ↦ ?_,
    fun u ↦ ?_⟩
  -- `I u` is the Sobolev version of the Lagrange function with nodal values `L_a u`.
  · have h := happrox M hσ hM L hL s hs u _ (hIL (Wkp.firstOrder s u))
    simp only [LinearEquiv.apply_symm_apply] at h
    have hle (m : ℕ) := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (mul_nonneg
        (pow_nonneg (M.cell i).cellDiam_nonneg m)
          (apply_nonneg (Wkp.seminorm (s + 1) (s + 1) le_rfl)
            (Wkp.restrictL (M.cellOpen_le_domainOpens i) (s + 1) u))) p.toReal)
    exact ⟨h.1.trans (hle _), h.2.trans (hle _)⟩
  · have h := hstab M hσ hM L hL u _ (hIL u)
    simp only [LinearEquiv.apply_symm_apply] at h
    refine h.trans (Real.rpow_le_rpow (by positivity) ?_ ENNReal.toReal_nonneg)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end TauCeti.SimplicialMesh
