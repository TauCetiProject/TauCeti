/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor

/-!
# Facet traces of Sobolev functions on a simplicial mesh

Let two cells of a conforming simplicial mesh of `ℝᵈ` (`d = n + 1`) meet in a common closed facet.
This file proves that a function in `W^{1,p}` of the open mesh region, `1 ≤ p < ∞`, has the same
trace on that facet from both cells
(`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`). So a
Sobolev function has no jump across the shared facets of a mesh. For oriented facets,
`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some` gives this equality
directly from the neighbour relation. Applied to a weak directional derivative, it shows that
the two outward normal derivative traces are opposite.

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero`).
-/

public section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure]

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
    (u : W1p μ M.domainOpens p) :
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
  have hnull := SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero
    (M.sharesFacet_of_closedInterior_faceOpposite_eq hl)
  rw [Nat.add_sub_cancel, ← hl] at hnull
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell j).faceOpposite l).closedInterior, x ∈ M.domainOpens :=
    (ae_restrict_iff' ((M.cell j).faceOpposite l).isClosed_closedInterior.measurableSet).2
      (ae_subset.2 hnull)
  filter_upwards [hae, (ae_restrict_iff' M.domainOpens.isOpen.measurableSet).1 htr] with x hx h
  exact h hx

variable (M : SimplicialMesh (n + 1))

/-- **Zero trace on boundary facets.** On a boundary facet of a mesh, the trace of the restriction
to the cell of a function in `W^{1,p}_0` of the open mesh domain vanishes. -/
theorem facetTrace_restrictL_eq_zero_of_isBoundaryFacet (hp : p ≠ ⊤) {i : Fin M.numCells}
    {a : Fin (n + 2)} (h : M.IsBoundaryFacet i a) {v : W1p μ M.domainOpens p}
    (hv : v ∈ w1p0Submodule μ M.domainOpens p) :
    (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) v) = 0 :=
  (M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule finrank_euclideanSpace_fin hp a
    (M.cellOpen_le_domainOpens i)
    (by rw [coe_domainOpens, frontier_interior_domain]; exact h.closedInterior_subset_frontier) hv

variable {i j : Fin M.numCells} {a b : Fin (n + 2)}

/-- Across a shared facet the cell traces of a global `W^{1,p}` function agree for
surface-almost every point, for every finite `p ≥ 1`. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
        (μHE[n] : Measure _).restrict ((M.cell i).faceOpposite a).closedInterior]
    (M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have hi : ¬M.IsBoundaryFacet i a := by rw [← M.neighborFacet_eq_none_iff, h]; simp
  have htr := (M.cell i).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j)
    finrank_euclideanSpace_fin hp (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h).symm
    (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell i).faceOpposite a).closedInterior, x ∈ M.domainOpens :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at htr

/-- Outward normal derivative traces of the two cell restrictions of a global
`W^{m+2,p}` function are opposite almost everywhere on a shared facet. -/
theorem facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) {m : ℕ} (u : Wkp μ M.domainOpens p (m + 2)) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u))) =ᵐ[
        (μHE[n] : Measure _).restrict ((M.cell i).faceOpposite a).closedInterior]
    -⇑((M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell j).facetNormal b) (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens j) (m + 2) u)))) := by
  have hn := M.facetNormal_eq_neg_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  rw [hn, Wkp.lineDerivL_neg_left, neg_apply, ← Wkp.firstOrderL_apply, map_neg, map_neg]
  refine (Lp.coeFn_neg _).trans (Filter.EventuallyEq.neg ?_)
  have hres (l : Fin M.numCells) (v : EuclideanSpace ℝ (Fin (n + 1))) :
      Wkp.firstOrder m (Wkp.lineDerivL v (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens l) (m + 2) u)) =
      W1p.restrictL (M.cellOpen_le_domainOpens l)
        (Wkp.firstOrder m (Wkp.lineDerivL v (m + 1) u)) := by
    rw [Wkp.lineDerivL_restrictL]
    have ht := Wkp.toOrderL_restrictL (M.cellOpen_le_domainOpens l) (Nat.succ_pos m)
      (Wkp.lineDerivL v (m + 1) u)
    rw [Wkp.toOrderL_one_left_apply, Wkp.restrictL_one, Wkp.toOrderL_one_left_apply] at ht
    exact ht
  rw [Wkp.firstOrderL_apply, hres, hres]
  exact M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (μ := μ) hp h _

end TauCeti.SimplicialMesh
