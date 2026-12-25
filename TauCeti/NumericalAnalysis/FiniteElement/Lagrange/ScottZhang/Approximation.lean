/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Walk.Variation
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.WeightBound
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Local approximation by Scott–Zhang interpolation

Let `L_a` be Scott–Zhang moment functionals at the global nodes of a mesh of `ℝᵈ` (`d = n + 1`)
with connected stars, of positive degree `k` and finite exponent `p`. For `s ≤ k` and
`u ∈ W^{s+1,p}`, let `v` be the Lagrange function of degree `k` with nodal values `v(a) = L_a u`.
When `L` is the family returned by `TauCeti.SimplicialMesh.exists_scottZhangProjection` together
with its projection `I`, the Sobolev version of `v` is `I u`. This file proves the local
approximation estimate on every cell `K`,

`‖u - v‖_{Lᵖ(K)} + h_K ‖∇(u - v)‖_{Lᵖ(K)} ≤
  C ∑_{K' ∩ K ≠ ∅} (h_K / h_K') ^ (d/p) h_K' ^ (s+1) |u|_{s+1,p,K'}`,

where `C` depends only on `d, k, s, p` and the shape bound `σ` of the cells meeting `K`
(`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_of_isScottZhangNodeFunctional`).
In dimension at least two, neighbouring cells of a shape-regular mesh with connected stars have
comparable diameters, and the bound becomes `C h_K ^ (s+1) ∑_{K' ∩ K ≠ ∅} |u|_{s+1,p,K'}`
(`TauCeti.SimplicialMesh.exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellDiam_pow`).

## The argument

On each cell `K'` the Bramble–Hilbert lemma gives a polynomial `q_K'` of degree at most `s` with
`‖u - q_K'‖_{Lᵖ(K')} + h_K' ‖∇(u - q_K')‖_{Lᵖ(K')} ≤ C h_K' ^ (s+1) |u|_{s+1,p,K'}`. On `K`, the
function `v - q_K` is a polynomial of degree at most `k`, so it is bounded on `K` in the scaled norm
by its values at the Lagrange nodes of `K`. At such a node `a`:

* the functional `L_a` reproduces polynomials and is bounded on a cell `K_a` containing `a`, so
  `L_a u - q_{K_a}(a) = L_a (u - q_{K_a})` is bounded by the error of `q_{K_a}` on `K_a`;
* two cells `K'` and `K''` containing `a` and sharing a facet `F` give
  `q_K'(a) - q_K''(a) = ∫_F g (q_K' - u) + ∫_F g (u - q_K'')` for a polynomial weight `g` that
  reproduces evaluation at `a`, since the traces of `u` on `F` from the two cells agree almost
  everywhere on the whole of `F`
  (`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`). The
  scaled trace bound controls both integrals by the errors of `q_K'` and `q_K''`;
* since the star of `a` is connected through shared facets, `q_{K_a}(a) - q_K(a)` is bounded by
  summing these comparisons along a path in the star, which visits every cell at most once
  (`SimpleGraph.Walk.IsPath.abs_sub_add_add_le_two_nsmul_sum`).

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, §4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8, (4.8.10)–(4.8.12).
-/

public section

noncomputable section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The error of `w` on the cell `i` in the scaled first-order norm
`h_K ^ (-d/p) (‖w‖_{Lᵖ(K)} + h_K ‖∇w‖_{Lᵖ(K)})`, which bounds point values of polynomials and
moments of `w` on `K`. -/
private def cellErr (M : SimplicialMesh (n + 1)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin M.numCells)
    (w : W1p volume M.domainOpens p) : ℝ :=
  (M.cell i).cellDiam ^ (-((n + 1) * (1 / p).toReal)) *
    (‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ +
      (M.cell i).cellDiam * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖)

private theorem cellErr_nonneg (M : SimplicialMesh (n + 1)) (i : Fin M.numCells)
    (w : W1p volume M.domainOpens p) : 0 ≤ cellErr M p i w :=
  mul_nonneg (Real.rpow_nonneg (M.cell i).cellDiam_nonneg _)
    (add_nonneg (norm_nonneg _) (mul_nonneg (M.cell i).cellDiam_nonneg (norm_nonneg _)))

/-- **A facet moment of a Sobolev function against a polynomial.** Let `g` be a polynomial weight
reproducing evaluation at `a` on the closed facet of the cell `i` opposite `m`, for polynomials
of degree at most `k`. If `Q` is represented by a polynomial `r` of degree at most `k`, the moment
of the facet trace of `u` against `g` differs from `r a` by at most `C` times the error of `Q` on
the cell. -/
private theorem exists_abs_setIntegral_mul_facetTrace_sub_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {i : Fin M.numCells} (m : Fin (n + 2)),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1))} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        a ∈ ((M.cell i).faceOpposite m).closedInterior → g ∈ polynomialsDegLE (Fin (n + 1)) k →
        (∀ f ∈ polynomialsDegLE (Fin (n + 1)) k,
          ∫ x in ((M.cell i).faceOpposite m).closedInterior, g x * f x ∂μHE[n] = f a) →
        ∀ (u Q : W1p volume M.domainOpens p) {r : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          r ∈ polynomialsDegLE (Fin (n + 1)) k →
          W1p.value Q =ᵐ[volume.restrict M.domainOpens] r →
          |(∫ x in ((M.cell i).faceOpposite m).closedInterior,
              g x * (M.cell i).facetTrace finrank_euclideanSpace_fin hp m
                (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x ∂μHE[n]) - r a| ≤
            C * cellErr M p i (u - Q) := by
  obtain ⟨C, hC, hfacet⟩ := exists_abs_setIntegral_mul_facetTrace_le (n := n) hp k σ
  refine ⟨C, hC, fun M i m hσ a g ha hg hmom u Q r hr hQ ↦ ?_⟩
  have hle := M.cellOpen_le_domainOpens i
  set F := ((M.cell i).faceOpposite m).closedInterior
  set tr := (M.cell i).facetTrace (μ := volume) finrank_euclideanSpace_fin hp m
  -- The weighted traces are integrable, by Hölder's inequality.
  have hint (w : W1p volume (M.cell i).cellOpen p) :
      Integrable (fun x ↦ g x * tr w x) ((μHE[n] : Measure _).restrict F) := by
    have hg' := ((M.cell i).faceOpposite m).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
      hg p.conjExponent
    exact ((Lp.memLp (tr w)).integrable_mul hg').congr (ae_of_all _ fun x ↦ mul_comm _ _)
  -- The trace of the polynomial `Q` is `r`, whose moment is `r a`.
  have hQtr : tr (W1p.restrictL hle Q) =ᵐ[(μHE[n] : Measure _).restrict F] r :=
    (M.cell i).facetTrace_ae_eq_of_continuousOn _ hp m
      (contDiff_of_mem_polynomialsDegLE (n := 0) hr).continuous.continuousOn
      ((W1p.value_restrictL_ae hle Q).trans (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 hle) hQ))
  have hra : r a = ∫ x in F, g x * tr (W1p.restrictL hle Q) x ∂μHE[n] :=
    (hmom r hr).symm.trans (integral_congr_ae (hQtr.mono fun x hx ↦ by simp only [hx]))
  have hsub : (∫ x in F, g x * tr (W1p.restrictL hle u) x ∂μHE[n]) - r a =
      ∫ x in F, g x * tr (W1p.restrictL hle (u - Q)) x ∂μHE[n] := by
    rw [hra, ← integral_sub (hint _) (hint _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (tr (W1p.restrictL hle u)) (tr (W1p.restrictL hle Q))]
      with x hx
    rw [map_sub, map_sub, hx, Pi.sub_apply, mul_sub]
  rw [hsub, cellErr, ← mul_assoc]
  exact hfacet (M.cell i) hσ m ha hg hmom _

/-- **Traces of a Sobolev function from two cells sharing a facet agree.** If the closed facets
of the cells `j` and `j'` opposite `l` and `l'` are both the intersection of the two cells, then
the facet traces of the restrictions of `u ∈ W^{1,p}` of the mesh region to the two cells agree
almost everywhere on the whole common facet, for `1 ≤ p < ∞`. -/
theorem facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq (hp : p ≠ ⊤)
    {M : SimplicialMesh (n + 1)} {j j' : Fin M.numCells} {l l' : Fin (n + 2)}
    (hl : ((M.cell j).faceOpposite l).closedInterior =
      (M.cell j).closedInterior ∩ (M.cell j').closedInterior)
    (hl' : ((M.cell j').faceOpposite l').closedInterior =
      (M.cell j').closedInterior ∩ (M.cell j).closedInterior)
    (u : W1p volume M.domainOpens p) :
    (M.cell j).facetTrace finrank_euclideanSpace_fin hp l
        (W1p.restrictL (M.cellOpen_le_domainOpens j) u) =ᵐ[(μHE[n] : Measure _).restrict
          ((M.cell j).closedInterior ∩ (M.cell j').closedInterior)]
      (M.cell j').facetTrace finrank_euclideanSpace_fin hp l'
        (W1p.restrictL (M.cellOpen_le_domainOpens j') u) := by
  rw [← hl]
  have htr := (M.cell j).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j')
    finrank_euclideanSpace_fin hp (by rw [hl, hl', inter_comm]) (M.cellOpen_le_domainOpens j)
    (M.cellOpen_le_domainOpens j') u
  -- The common facet lies in the open region up to a null set.
  have hnull := SharesFacet.euclideanHausdorffMeasure_inter_diff_eq_zero
    (M.sharesFacet_of_closedInterior_faceOpposite_eq hl)
  rw [Nat.add_sub_cancel, ← hl] at hnull
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell j).faceOpposite l).closedInterior, x ∈ M.domainOpens := by
    rw [ae_restrict_iff' ((M.cell j).faceOpposite l).isClosed_closedInterior.measurableSet]
    exact (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun x hx hxS ↦ by
      by_contra h
      exact hx ⟨hxS, h⟩
  filter_upwards [hae, (ae_restrict_iff' M.domainOpens.isOpen.measurableSet).1 htr] with x hx h
  exact h hx

/-- **Comparison across a shared facet.** If the cells `j` and `j'` share a facet and `P`, `P'`
are represented by polynomials `q`, `q'` of degree at most `k`, then at every common point `a`,
`|q a - q' a|` is at most `C` times the sum of the errors of `P` on `j` and of `P'` on `j'`. -/
private theorem exists_abs_sub_le_of_sharesFacet (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) {j j' : Fin M.numCells}, M.SharesFacet j j' →
      (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball →
      (M.cell j').cellDiam ≤ σ * (M.cell j').cellInball →
      ∀ (u P P' : W1p volume M.domainOpens p) {q q' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        q ∈ polynomialsDegLE (Fin (n + 1)) k → q' ∈ polynomialsDegLE (Fin (n + 1)) k →
        W1p.value P =ᵐ[volume.restrict M.domainOpens] q →
        W1p.value P' =ᵐ[volume.restrict M.domainOpens] q' →
        ∀ a ∈ (M.cell j).closedInterior ∩ (M.cell j').closedInterior,
          |q a - q' a| ≤ C * (cellErr M p j (u - P) + cellErr M p j' (u - P')) := by
  obtain ⟨C, hC, hmoment⟩ := exists_abs_setIntegral_mul_facetTrace_sub_le (n := n) hp k σ
  refine ⟨C, hC, fun M j j' hjj' hσ hσ' u P P' q q' hq hq' hP hP' a ha ↦ ?_⟩
  -- The common facet, seen from both cells.
  obtain ⟨l, hl⟩ := hjj'.exists_closedInterior_faceOpposite_eq
  obtain ⟨l', hl'⟩ := hjj'.symm.exists_closedInterior_faceOpposite_eq
  set S := ((M.cell j).faceOpposite l).closedInterior
  have hS : S = ((M.cell j').faceOpposite l').closedInterior := by rw [hl, hl', inter_comm]
  have haS : a ∈ S := hl ▸ ha
  obtain ⟨g, hg, hmom⟩ :=
    ((M.cell j).faceOpposite l).exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure k
      haS
  have h₁ := hmoment M l hσ haS hg hmom u P hq hP
  have h₂ := hmoment M l' hσ' (hS ▸ haS) hg (hS ▸ hmom) u P' hq' hP'
  have heq : (∫ x in S, g x * (M.cell j).facetTrace finrank_euclideanSpace_fin hp l
        (W1p.restrictL (M.cellOpen_le_domainOpens j) u) x ∂μHE[n]) =
      ∫ x in ((M.cell j').faceOpposite l').closedInterior,
        g x * (M.cell j').facetTrace finrank_euclideanSpace_fin hp l'
          (W1p.restrictL (M.cellOpen_le_domainOpens j') u) x ∂μHE[n] := by
    have htr := facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq hp hl hl' u
    rw [← hl] at htr
    rw [← setIntegral_congr_set (by rw [hS] : S =ᵐ[(μHE[n] : Measure _)]
      ((M.cell j').faceOpposite l').closedInterior)]
    exact integral_congr_ae (htr.mono fun x hx ↦ by simp only [hx])
  rw [← heq] at h₂
  set T := ∫ x in S, g x * (M.cell j).facetTrace finrank_euclideanSpace_fin hp l
    (W1p.restrictL (M.cellOpen_le_domainOpens j) u) x ∂μHE[n]
  calc |q a - q' a| = |(T - q' a) - (T - q a)| := by rw [sub_sub_sub_cancel_left]
    _ ≤ |T - q' a| + |T - q a| := abs_sub _ _
    _ ≤ C * cellErr M p j' (u - P') + C * cellErr M p j (u - P) := add_le_add h₂ h₁
    _ = _ := by ring

open scoped Classical in
/-- **Comparison across a star.** On a mesh with connected stars, let `P_j` be represented by
polynomials `q_j` of degree at most `k` on all cells. If the cells containing a point `a` satisfy
the shape bound, then for any two cells `i` and `i'` containing `a`, `|q_i a - q_i' a|` is at most
`C` times the sum of the errors of `P_j` on the cells `j` containing `a`. -/
private theorem exists_abs_sub_le_of_mem (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ (u : W1p volume M.domainOpens p) (P : Fin M.numCells → W1p volume M.domainOpens p)
        (q : Fin M.numCells → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ j, q j ∈ polynomialsDegLE (Fin (n + 1)) k) →
        (∀ j, W1p.value (P j) =ᵐ[volume.restrict M.domainOpens] q j) →
        ∀ {a : EuclideanSpace ℝ (Fin (n + 1))},
        (∀ j, a ∈ (M.cell j).closedInterior → (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        ∀ {i i' : Fin M.numCells}, a ∈ (M.cell i).closedInterior → a ∈ (M.cell i').closedInterior →
          |q i a - q i' a| ≤
            C * ∑ j with a ∈ (M.cell j).closedInterior, cellErr M p j (u - P j) := by
  obtain ⟨C, hC, hcmp⟩ := exists_abs_sub_le_of_sharesFacet (n := n) hp k σ
  refine ⟨2 * C, by positivity, fun M hM u P q hq hP a hσ i i' hi hi' ↦ ?_⟩
  -- The cells containing `a`, joined when they share a facet.
  let G : SimpleGraph (Fin M.numCells) := SimpleGraph.fromRel fun j j' ↦
    M.SharesFacet j j' ∧ a ∈ (M.cell j).closedInterior ∧ a ∈ (M.cell j').closedInterior
  have hreach : G.Reachable i i' := (SimpleGraph.reachable_iff_reflTransGen i i').2
    (Relation.ReflTransGen.mono (fun x y hxy ↦
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy.left.ne, .inl hxy⟩) _ _
      (M.hasConnectedStars_iff.1 hM a i i' hi hi'))
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  let c : Fin M.numCells → ℝ := fun j ↦
    if a ∈ (M.cell j).closedInterior then C * cellErr M p j (u - P j) else 0
  have hc (j : Fin M.numCells) : 0 ≤ c j := by
    dsimp only [c]
    split_ifs
    exacts [mul_nonneg hC (cellErr_nonneg M j _), le_rfl]
  -- Neighbours along the path are compared across their common facet.
  have hstep (x y : Fin M.numCells) (h : M.SharesFacet x y ∧ a ∈ (M.cell x).closedInterior ∧
      a ∈ (M.cell y).closedInterior) : |q x a - q y a| ≤ c x + c y := by
    obtain ⟨hxy, hx, hy⟩ := h
    simp only [c, hx, hy, ↓reduceIte, ← mul_add]
    exact hcmp M hxy (hσ x hx) (hσ y hy) u (P x) (P y) (hq x) (hq y) (hP x) (hP y) a ⟨hx, hy⟩
  have hpath := hw.abs_sub_add_add_le_two_nsmul_sum (f := fun j ↦ q j a) (c := c)
    fun x y hxy ↦ by
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
      · exact hstep x y h
      · rw [abs_sub_comm, add_comm]
        exact hstep y x h
  have hsum : ∑ j ∈ w.support.toFinset, c j ≤ ∑ j, c j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hc j
  rw [Finset.mul_sum, Finset.sum_filter]
  calc |q i a - q i' a| ≤ |q i a - q i' a| + c i + c i' := by linarith [hc i, hc i']
    _ ≤ 2 • ∑ j ∈ w.support.toFinset, c j := hpath
    _ ≤ 2 • ∑ j, c j := nsmul_le_nsmul_right hsum 2
    _ = _ := by
      rw [two_nsmul, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      split_ifs <;> ring

open scoped Classical in
/-- **The nodal error.** On a mesh with connected stars, let `P_j` be represented by polynomials
`q_j` of degree at most `k` on all cells, and let the cells meeting the cell `i` satisfy the shape
bound. Then at every global node `a` of the cell `i`, a Scott–Zhang functional `L` at `a` satisfies
`|L u - q_i a| ≤ C ∑ e_j`, the sum of the errors `e_j` of `P_j` on the cells `j` meeting `i`. -/
private theorem exists_abs_apply_sub_le (hp : p ≠ ⊤) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ (u : W1p volume M.domainOpens p) (P : Fin M.numCells → W1p volume M.domainOpens p)
        (q : Fin M.numCells → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ j, q j ∈ polynomialsDegLE (Fin (n + 1)) k) →
        (∀ j, W1p.value (P j) =ᵐ[volume.restrict M.domainOpens] q j) →
        ∀ i : Fin M.numCells,
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        ∀ {a : M.globalNodes k} {L : StrongDual ℝ (W1p volume M.domainOpens p)},
          M.IsScottZhangNodeFunctional hp a L → a.val ∈ (M.cell i).closedInterior →
          |L u - q i a| ≤
            C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              cellErr M p j (u - P j) := by
  obtain ⟨C₁, hC₁, hnode⟩ := exists_abs_le_of_isScottZhangNodeFunctional (n := n) hp k σ
  obtain ⟨C₂, hC₂, hstar⟩ := exists_abs_sub_le_of_mem (n := n) hp k σ
  refine ⟨C₁ + C₂, by positivity, fun M hM u P q hq hP i hσ a L hL ha ↦ ?_⟩
  set E := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
    cellErr M p j (u - P j)
  -- The functional `L` is bounded on a cell `j` containing `a`, and reproduces `q j`.
  obtain ⟨j, haj, hj⟩ := hnode M hL
  have hij : ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty := ⟨a, ha, haj⟩
  have h₁ : |L u - q j a| ≤ C₁ * cellErr M p j (u - P j) := by
    have hLq : L (P j) = q j a := hL.apply_eq_of_value_ae_eq_polynomial ⟨q j, hq j⟩ (hP j)
    rw [← hLq, ← map_sub, cellErr, ← mul_assoc]
    exact hj (hσ j hij) (u - P j)
  -- The polynomials of the cells `j` and `i` are compared through the star of `a`.
  have h₂ := hstar M hM u P q hq hP (a := a.val) (fun j' hj' ↦ hσ j' ⟨a, ha, hj'⟩) haj ha
  have hsub : ∑ j' with a.val ∈ (M.cell j').closedInterior, cellErr M p j' (u - P j') ≤ E :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j' hj' ↦ by
      rw [Finset.mem_filter] at hj' ⊢
      exact ⟨hj'.left, a, ha, hj'.right⟩) fun j' _ _ ↦ cellErr_nonneg M j' _
  have hj : cellErr M p j (u - P j) ≤ E :=
    Finset.single_le_sum (f := fun j ↦ cellErr M p j (u - P j))
      (fun j' _ ↦ cellErr_nonneg M j' _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  calc |L u - q i a| ≤ |L u - q j a| + |q j a - q i a| := abs_sub_le _ _ _
    _ ≤ C₁ * E + C₂ * E := add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hj hC₁))
        (h₂.trans (mul_le_mul_of_nonneg_left hsub hC₂))
    _ = _ := by ring

/-- **The Bramble–Hilbert lemma in the scaled norm.** On a cell satisfying the shape bound, some
polynomial of degree at most `s` approximates `u ∈ W^{s+1,p}` with error
`e ≤ C h ^ (-d/p) h ^ (s+1) |u|_{s+1,p}` on the cell. -/
private theorem exists_polynomial_cellErr_le (σ : ℝ) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)) (u : Wkp volume M.domainOpens p (s + 1))
      (j : Fin M.numCells), (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball →
      ∃ (q : polynomialsDegLE (Fin (n + 1)) s) (P : W1p volume M.domainOpens p),
        W1p.value P =ᵐ[volume.restrict M.domainOpens] q ∧
        cellErr M p j (Wkp.firstOrder s u - P) ≤
          C * (M.cell j).cellDiam ^ (-((n + 1) * (1 / p).toReal)) * (M.cell j).cellDiam ^ (s + 1) *
            Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u) := by
  obtain ⟨C, hC, happrox⟩ := exists_polynomial_norm_sub_le (d := n + 1) (p := p) σ s
  refine ⟨2 * C, by positivity, fun M u j hσ ↦ ?_⟩
  obtain ⟨q, P, hP, h₀, h₁, -⟩ := happrox (M.cell j) hσ
    (M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain)
    (M.cellOpen_le_domainOpens j) u
  refine ⟨q, P, hP, ?_⟩
  have hh := (M.cell j).cellDiam_nonneg
  rw [cellErr, mul_comm (2 * C), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh _)
  calc _ ≤ C * (M.cell j).cellDiam ^ (s + 1) * _ +
        (M.cell j).cellDiam * (C * (M.cell j).cellDiam ^ s * _) :=
        add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hh)
    _ = _ := by ring

open scoped Classical in
/-- **Local approximation in terms of cellwise errors.** On a mesh with connected stars, let `L_a`
be Scott–Zhang functionals at the global nodes, `u ∈ W^{1,p}` and `v` the Lagrange function of
degree `k` with `v(a) = L_a u`. Let `P_j` be represented by polynomials `q_j` of degree at most `k`.
On a cell `K` such that all cells meeting `K` satisfy the shape bound,
`‖u - v‖_{Lᵖ(K)} + h_K ‖∇(u - v)‖_{Lᵖ(K)} ≤ C h_K ^ (d/p) ∑ e_j`, the sum of the errors `e_j` of
`P_j` on the cells `j` meeting `K`. -/
private theorem exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellErr (hp : p ≠ ⊤)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1), M.HasConnectedStars →
      ∀ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) →
      ∀ (u : W1p volume M.domainOpens p) (v : M.lagrangeSpace k),
      (∀ a : M.globalNodes k, v.val a = L a u) →
      ∀ (P : Fin M.numCells → W1p volume M.domainOpens p)
        (q : Fin M.numCells → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        (∀ j, q j ∈ polynomialsDegLE (Fin (n + 1)) k) →
        (∀ j, W1p.value (P j) =ᵐ[volume.restrict M.domainOpens] q j) →
        ∀ i : Fin M.numCells,
        (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) →
        let w := W1p.restrictL (M.cellOpen_le_domainOpens i)
          (u - (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))
        ‖W1p.value w‖ + (M.cell i).cellDiam * ‖W1p.gradient w‖ ≤
          C * (M.cell i).cellDiam ^ ((n + 1) * (1 / p).toReal) *
            ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
              cellErr M p j (u - P j) := by
  obtain ⟨C₂, hC₂, hnodal⟩ := exists_abs_apply_sub_le (n := n) hp k σ
  obtain ⟨C₃, hC₃, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := n + 1) (p := p) σ k
  refine ⟨1 + C₃ * C₂, by positivity, fun M hM L hL u v hv P q hq hP i hσ ↦ ?_⟩
  set e : ℝ := (n + 1) * (1 / p).toReal with he
  set K := M.cell i
  intro w
  have hle := M.cellOpen_le_domainOpens i
  set E := ∑ j with (K.closedInterior ∩ (M.cell j).closedInterior).Nonempty, cellErr M p j (u - P j)
  -- On `K`, `v - q_K` is a polynomial with small values at the nodes.
  set z := W1p.restrictL hle ((M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) - P i)
  have hz : W1p.value z =ᵐ[volume.restrict (K.cellOpen : Set _)]
      (M.cellPolynomial k i v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) - q i := by
    rw [show z = _ from map_sub _ _ _]
    filter_upwards [W1p.value_sub_ae (W1p.restrictL hle (M.lagrangeEquivW1p k p v : W1p _ _ p))
        (W1p.restrictL hle (P i)),
      M.value_restrictL_ae_cellPolynomial v (M.value_lagrangeEquivW1p_ae (p := p) v) i,
      (W1p.value_restrictL_ae hle (P i)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle) (hP i))]
      with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, Pi.sub_apply]
  have hzK := hpoly K (hσ i (M.nonempty_closedInterior_inter_self i)) z
    (sub_mem (M.cellPolynomial k i v).property (hq i)) hz (B := C₂ * E) fun α ↦ by
      have hα := K.node_mem_closedInterior hk α
      let a : M.globalNodes k :=
        ⟨K.node k α, M.range_node_subset_globalNodes k i (mem_range_self α)⟩
      rw [Pi.sub_apply, ← M.eqOn_cellPolynomial k v i hα, show K.node k α = a.val from rfl, hv a]
      exact hnodal M hM u P q hq hP i hσ (hL a) hα
  have hpe : ((n + 1 : ℕ) : ℝ) / p.toReal = e := by
    rw [he, ENNReal.toReal_div, ENNReal.toReal_one]
    push_cast
    ring
  rw [hpe] at hzK
  -- On `K`, `u - v = (u - q_K) - (v - q_K)`, and the error of `q_K` on `K` is one term of `E`.
  set y := W1p.restrictL hle (u - P i)
  have hw : w = y - z := by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hh := K.cellDiam_pos
  have hy : ‖W1p.value y‖ + K.cellDiam * ‖W1p.gradient y‖ ≤ K.cellDiam ^ e * E := by
    have h := Finset.single_le_sum (f := fun j ↦ cellErr M p j (u - P j))
      (s := {j | (K.closedInterior ∩ (M.cell j).closedInterior).Nonempty})
      (fun j _ ↦ cellErr_nonneg M j _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, M.nonempty_closedInterior_inter_self i⟩)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hh.le e))
    rw [cellErr, ← mul_assoc, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hw, map_sub, map_sub]
  have h₁ := norm_sub_le (W1p.value y) (W1p.value z)
  have h₂ := mul_le_mul_of_nonneg_left (norm_sub_le (W1p.gradient y) (W1p.gradient z)) hh.le
  linarith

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
  obtain ⟨C₁, hC₁, hBH⟩ := exists_polynomial_cellErr_le (n := n) (p := p) σ s
  obtain ⟨C₂, hC₂, hlocal⟩ := exists_norm_value_sub_add_mul_norm_gradient_sub_le_cellErr
    (n := n) hp hk σ
  refine ⟨C₂ * C₁, by positivity, fun M hM L hL u v hv i hσ ↦ ?_⟩
  set e : ℝ := (n + 1) * (1 / p).toReal
  set K := M.cell i
  -- Bramble–Hilbert polynomials `q_j` of `u` on the cells meeting `K`, and `0` on the others.
  have hex (j : Fin M.numCells) : ∃ (q : polynomialsDegLE (Fin (n + 1)) s)
      (P : W1p volume M.domainOpens p), W1p.value P =ᵐ[volume.restrict M.domainOpens] q ∧
      ((K.closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        cellErr M p j (Wkp.firstOrder s u - P) ≤
          C₁ * (M.cell j).cellDiam ^ (-e) * (M.cell j).cellDiam ^ (s + 1) *
            Wkp.seminorm (s + 1) (s + 1) le_rfl
              (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)) := by
    by_cases hj : (K.closedInterior ∩ (M.cell j).closedInterior).Nonempty
    · obtain ⟨q, P, hP, hq⟩ := hBH M u j (hσ j hj)
      exact ⟨q, P, hP, fun _ ↦ hq⟩
    · exact ⟨0, 0, (W1p.value_zero_ae (mu := volume)).trans (by simp), fun h ↦ (hj h).elim⟩
  choose q P hP hq using hex
  refine (hlocal M hM L hL _ v hv P (fun j ↦ q j)
    (fun j ↦ polynomialsDegLE_mono _ hs (q j).property) hP i hσ).trans ?_
  -- Each error is bounded by Bramble–Hilbert on its cell.
  have hh := K.cellDiam_pos
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hhj := (M.cell j).cellDiam_pos
  refine (mul_le_mul_of_nonneg_left (hq j (Finset.mem_filter.1 hj).right)
    (Real.rpow_nonneg hh.le e)).trans_eq ?_
  rw [Real.div_rpow hh.le hhj.le, div_eq_mul_inv, ← Real.rpow_neg hhj.le]
  ring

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
  set κ : ℝ := max (σ ^ (⌊(1 + 2 * σ) ^ (n + 1)⌋₊ - 1)) 1
  refine ⟨C * κ ^ e * κ ^ (s + 1), by positivity, fun M hσ hM L hL u v hv i ↦ ?_⟩
  refine (happrox M hM L hL u v hv i fun j _ ↦ hσ j).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hij := (Finset.mem_filter.1 hj).right
  have hh := (M.cell i).cellDiam_nonneg
  have hhj := (M.cell j).cellDiam_nonneg
  -- Neighbouring cells have comparable diameters.
  have hcmp {a b : Fin M.numCells}
      (hab : ((M.cell a).closedInterior ∩ (M.cell b).closedInterior).Nonempty) :
      (M.cell a).cellDiam ≤ κ * (M.cell b).cellDiam :=
    (M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (by omega) hσ hM hab).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.cell b).cellDiam_nonneg)
  have hratio : (M.cell i).cellDiam / (M.cell j).cellDiam ≤ κ :=
    (div_le_iff₀ (M.cell j).cellDiam_pos).2 (hcmp hij)
  have hpow : (M.cell j).cellDiam ^ (s + 1) ≤ κ ^ (s + 1) * (M.cell i).cellDiam ^ (s + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hhj (hcmp (by rwa [inter_comm])) _
  calc _ ≤ C * (κ ^ e * (κ ^ (s + 1) * (M.cell i).cellDiam ^ (s + 1)) *
        Wkp.seminorm (s + 1) (s + 1) le_rfl
          (Wkp.restrictL (M.cellOpen_le_domainOpens j) (s + 1) u)) := by
        gcongr
    _ = _ := by ring

end TauCeti.SimplicialMesh
