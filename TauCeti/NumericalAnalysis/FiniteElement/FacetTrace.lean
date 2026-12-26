/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor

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

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8 (a broken Sobolev function has a weak gradient iff its jumps vanish).
-/

public section

open Affine MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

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
  set F := ((M.cell i).faceOpposite a).closedInterior
  have hF : MeasurableSet F := ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet
  have htrace := (M.cell i).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j)
    finrank_euclideanSpace_fin hp a b (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hFF : ((M.cell j).faceOpposite b).closedInterior = F :=
    M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h
  rw [Filter.EventuallyEq, ae_restrict_iff' ((hF.inter
    ((M.cell j).faceOpposite b).isClosed_closedInterior.measurableSet).inter
      M.domainOpens.isOpen.measurableSet)] at htrace
  have hmem := M.ae_mem_domainOpens_of_not_isBoundaryFacet (i := i) (j := a) fun hb ↦ by
    simp [M.neighborFacet_eq_none_iff.2 hb] at h
  simp only [Nat.add_sub_cancel] at hmem
  filter_upwards [ae_restrict_of_ae htrace, hmem, ae_restrict_mem hF] with x h₁ h₂ h₃
  exact h₁ ⟨⟨h₃, hFF.symm ▸ h₃⟩, h₂⟩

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
