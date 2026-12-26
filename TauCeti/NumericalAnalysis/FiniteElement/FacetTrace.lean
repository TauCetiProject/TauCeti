/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet

/-!
# Facet traces of Sobolev functions on a simplicial mesh

Let two cells of a conforming simplicial mesh of `ℝᵈ` (`d = n + 1`) meet in a common closed facet.
This file proves that a function in `W^{1,p}` of the open mesh region, `1 ≤ p < ∞`, has the same
trace on that facet from both cells
(`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`). So a
Sobolev function has no jump across the shared facets of a mesh.

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.SharesFacet.euclideanHausdorffMeasure_inter_diff_eq_zero`).
-/

public section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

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

end TauCeti.SimplicialMesh
