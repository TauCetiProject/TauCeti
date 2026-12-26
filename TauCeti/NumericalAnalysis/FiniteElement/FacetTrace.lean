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
# Traces of Sobolev functions on the facets of a mesh

A function of `W^{1,p}` of the open domain of a simplicial mesh, `1 ≤ p < ∞`, has a trace on each
facet of each cell, taken from inside that cell. On a facet shared by two cells the two traces are
equal almost everywhere
(`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some`): a Sobolev function
has no jump across the interior facets of a mesh. So the integral of a weighted trace over an
interior facet may be computed from either side
(`TauCeti.SimplicialMesh.setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some`). This compares
quantities attached to neighbouring cells, such as the polynomials approximating a Sobolev
function on each of them, and it is the consistency of the jump terms of nonconforming methods.
The statement for two distinct cells with a common closed facet is
`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`.

Applied to a weak directional derivative, the equality shows that the two outward normal derivative
traces are opposite
(`TauCeti.SimplicialMesh.facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some`).
These traces are bundled as the continuous linear map `TauCeti.SimplicialMesh.normalDerivTrace`
on Sobolev functions of order at least two on the mesh domain.
On a boundary facet, the trace of a function in `W^{1,p}_0` vanishes
(`TauCeti.SimplicialMesh.facetTrace_restrictL_eq_zero_of_isBoundaryFacet`).

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.ae_mem_domainOpens_of_not_isBoundaryFacet`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8 (a broken Sobolev function has a weak gradient iff its jumps vanish).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 38.2 and Theorem 38.10.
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
    finrank_euclideanSpace_fin hp a b
    (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell i).faceOpposite a).closedInterior, x ∈ M.domainOpens :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  have hset : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (((M.cell i).faceOpposite a).closedInterior ∩ ((M.cell j).faceOpposite b).closedInterior ∩
        M.domainOpens) = μHE[n].restrict ((M.cell i).faceOpposite a).closedInterior := by
    rw [← hF, inter_self, inter_comm, ← Measure.restrict_restrict
      M.domainOpens.isOpen.measurableSet, Measure.restrict_eq_self_of_ae_mem hae]
  rwa [hset] at htr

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

/-- The weighted integral of the trace of a Sobolev function over an interior facet is the same
from both cells containing the facet. -/
theorem setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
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

variable (hp : p ≠ ⊤) {m : ℕ}

/-- The trace of the outward normal derivative of a Sobolev function on each oriented
facet. The result is a surface Lᵖ class, independent of volume representatives. -/
noncomputable def normalDerivTrace (i : Fin M.numCells) (a : Fin (n + 2)) :
    Wkp μ M.domainOpens p (m + 2) →L[ℝ]
      Lp ℝ p ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior) :=
  ((M.cell i).normalDerivTrace finrank_euclideanSpace_fin hp a).comp
    (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2))

/-- Compute the normal derivative trace using the restriction to the open cell. -/
theorem normalDerivTrace_apply (i : Fin M.numCells) (a : Fin (n + 2))
    (u : Wkp μ M.domainOpens p (m + 2)) :
    M.normalDerivTrace hp i a u =
      (M.cell i).normalDerivTrace finrank_euclideanSpace_fin hp a
        (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u) := by
  rw [normalDerivTrace, ContinuousLinearMap.comp_apply]

/-- The cell normal derivative trace can also be taken by differentiating on the
mesh domain before restricting to the cell. -/
theorem normalDerivTrace_eq_facetTrace_restrictL (u : Wkp μ M.domainOpens p (m + 2))
    (i : Fin M.numCells) (a : Fin (n + 2)) :
    M.normalDerivTrace hp i a u =
      (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i)
          (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1) u))) := by
  rw [normalDerivTrace_apply, Simplex.normalDerivTrace_apply, Wkp.lineDerivL_restrictL,
    Wkp.firstOrder_restrictL]

/-- The outward normal derivative traces from neighbouring cells are opposite almost
everywhere on their common facet. -/
theorem normalDerivTrace_ae_eq_neg_of_neighborFacet_eq_some
    (h : M.neighborFacet i a = some (j, b)) (u : Wkp μ M.domainOpens p (m + 2)) :
    M.normalDerivTrace hp i a u =ᵐ[
        (μHE[n] : Measure _).restrict ((M.cell i).faceOpposite a).closedInterior]
      -⇑(M.normalDerivTrace hp j b u) := by
  rw [normalDerivTrace_apply, normalDerivTrace_apply, Simplex.normalDerivTrace_apply,
    Simplex.normalDerivTrace_apply]
  exact M.facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some hp h u

end TauCeti.SimplicialMesh
