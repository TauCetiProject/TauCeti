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
the two outward normal derivative traces are opposite
(`TauCeti.SimplicialMesh.facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some`).
On a boundary facet, the trace of a function in `W^{1,p}_0` vanishes
(`TauCeti.SimplicialMesh.facetTrace_restrictL_eq_zero_of_isBoundaryFacet`).

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.ae_mem_domainOpens_of_not_isBoundaryFacet`).
-/

public section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure]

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

/-- If two distinct cells have the same closed facet, the traces of a global `W^{1,p}`
function from the two cells agree almost everywhere on that facet for finite `p ≥ 1`. -/
theorem facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq (hp : p ≠ ⊤)
    (hij : i ≠ j) (hF : ((M.cell i).faceOpposite a).closedInterior =
      ((M.cell j).faceOpposite b).closedInterior) (u : W1p μ M.domainOpens p) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
        (μHE[n] : Measure _).restrict ((M.cell i).faceOpposite a).closedInterior]
    (M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have hi : ¬M.IsBoundaryFacet i a := by
    intro hb
    apply (M.isBoundaryFacet_iff.mp hb) j hij.symm
    rw [← M.closedInterior_faceOpposite_subset_iff, hF]
    exact (M.cell j).closedInterior_faceOpposite_subset_closedInterior b
  have htr := (M.cell i).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j)
    finrank_euclideanSpace_fin hp hF
    (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell i).faceOpposite a).closedInterior, x ∈ M.domainOpens :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at htr

/-- Across a shared facet the cell traces of a global `W^{1,p}` function agree for
surface-almost every point, for every finite `p ≥ 1`. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[
        (μHE[n] : Measure _).restrict ((M.cell i).faceOpposite a).closedInterior]
    (M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) u) :=
  M.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq hp
    (M.ne_of_neighborFacet_eq_some h).symm
    (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h).symm u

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
  rw [Wkp.firstOrderL_apply, Wkp.lineDerivL_restrictL, Wkp.firstOrder_restrictL,
    Wkp.lineDerivL_restrictL, Wkp.firstOrder_restrictL]
  exact M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (μ := μ) hp h _

end TauCeti.SimplicialMesh
