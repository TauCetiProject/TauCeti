/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet

/-!
# Traces of Sobolev functions on the interior facets of a mesh

A function of `W^{1,p}` of the open domain of a simplicial mesh, `1 ≤ p < ∞`, has a trace on each
facet of each cell, taken from inside that cell. On a facet shared by two cells the two traces are
equal almost everywhere
(`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some`): a Sobolev function
has no jump across the interior facets of a mesh. So the integral of a weighted trace over an
interior facet may be computed from either side
(`TauCeti.SimplicialMesh.setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some`). This compares
quantities attached to neighbouring cells, such as the polynomials approximating a Sobolev
function on each of them, and it is the consistency of the jump terms of nonconforming methods.
The statement for two cells whose intersection is a closed facet of both is
`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`.

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8 (a broken Sobolev function has a weak gradient iff its jumps vanish).
-/

public section

open Affine MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Traces of a Sobolev function from two cells sharing a facet agree.** If the closed facets
of the cells `j` and `j'` opposite `l` and `l'` are both the intersection of the two cells, then
the facet traces of the restrictions of `u ∈ W^{1,p}` of the mesh region to the two cells agree
almost everywhere on the whole common facet, for `1 ≤ p < ∞`. -/
theorem facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq (hp : p ≠ ⊤)
    {j j' : Fin M.numCells} {l l' : Fin (n + 2)}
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
  have htr := (M.cell j).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j')
    finrank_euclideanSpace_fin hp l l' (M.cellOpen_le_domainOpens j)
    (M.cellOpen_le_domainOpens j') u
  -- The common facet lies in the open region up to a null set.
  have hnull := SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero
    (M.sharesFacet_of_closedInterior_faceOpposite_eq hl)
  rw [Nat.add_sub_cancel] at hnull
  have hset : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (((M.cell j).faceOpposite l).closedInterior ∩ ((M.cell j').faceOpposite l').closedInterior ∩
        M.domainOpens) =
      μHE[n].restrict ((M.cell j).closedInterior ∩ (M.cell j').closedInterior) := by
    rw [hl, hl', inter_comm (M.cell j').closedInterior, inter_self]
    exact Measure.restrict_congr_set (ae_eq_set.2
      ⟨by rw [sdiff_eq_empty.2 inter_subset_left, measure_empty], by rwa [sdiff_self_inter]⟩)
  rwa [hset] at htr

/-- **Sobolev functions have no jump across an interior facet.** For `1 ≤ p < ∞`, if the facet of
the cell `i` opposite `a` is the facet of the cell `j` opposite `b`, the traces of a `W^{1,p}`
function on the open mesh domain from the two cells agree almost everywhere on it. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤) {i j : Fin M.numCells}
    {a b : Fin (n + 2)} (h : M.neighborFacet i a = some (j, b))
    (u : W1p volume M.domainOpens p) :
    (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) u)
      =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior]
      (M.cell j).facetTrace finrank_euclideanSpace_fin hp b
        (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have hij := M.closedInterior_inter_eq_of_neighborFacet_eq_some h
  have hji := M.closedInterior_inter_eq_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  have htr := M.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq hp hij.symm hji.symm u
  rwa [hij] at htr

/-- The weighted integral of the trace of a Sobolev function over an interior facet is the same
from both cells containing the facet. -/
theorem setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤) {i j : Fin M.numCells}
    {a b : Fin (n + 2)} (h : M.neighborFacet i a = some (j, b))
    (u : W1p volume M.domainOpens p) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ x in ((M.cell i).faceOpposite a).closedInterior, g x *
        (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
          (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x ∂μHE[n] =
      ∫ x in ((M.cell j).faceOpposite b).closedInterior, g x *
        (M.cell j).facetTrace finrank_euclideanSpace_fin hp b
          (W1p.restrictL (M.cellOpen_le_domainOpens j) u) x ∂μHE[n] :=
  (integral_congr_ae (M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some hp h u).mul_left).trans
    (congrArg (fun F ↦ ∫ x in F, g x * (M.cell j).facetTrace finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) u) x ∂μHE[n])
      (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h).symm)

end TauCeti.SimplicialMesh
