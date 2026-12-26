/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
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
The statement for two cells with equal closed facets on the interior of the mesh is
`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq`.

The traces from two simplices inside an open set agree almost everywhere on the part of the common
facet inside that set (`Affine.Simplex.facetTrace_restrictL_ae_eq_facetTrace_restrictL`). For the
mesh region, the remaining part of the facet is null
(`TauCeti.SimplicialMesh.ae_mem_domainOpens_of_not_isBoundaryFacet`).
On boundary facets the trace of a function with zero boundary values vanishes
(`TauCeti.SimplicialMesh.facetTrace_restrictL_eq_zero_of_isBoundaryFacet`).

For a Sobolev function of order at least two, the same interior comparison applies to
weak directional derivatives. The two outward normals are opposite, so the normal
derivative traces on a shared facet sum to zero almost everywhere.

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

variable {n : ℕ} (M : SimplicialMesh (n + 1)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure]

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

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "μF(" i ", " a ")" =>
  Measure.restrict (μHE[n] : Measure E)
    (Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a))

variable (hp : p ≠ ∞) {i j : Fin M.numCells} {a b : Fin (n + 2)}

local notation "tr(" i ", " a ")" =>
  Affine.Simplex.facetTrace (μ := μ) (M.cell i) finrank_euclideanSpace_fin hp a

/-- A Sobolev function on the mesh domain has matching traces from cells with
a common interior facet, for every finite exponent. -/
theorem facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq
    (hi : ¬ M.IsBoundaryFacet i a)
    (hS : ((M.cell i).faceOpposite a).closedInterior = ((M.cell j).faceOpposite b).closedInterior)
    (u : W1p μ M.domainOpens p) :
    tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[μF(i, a)]
      tr(j, b) (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have htr := (M.cell i).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j)
    finrank_euclideanSpace_fin hp a b (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hmem : ∀ᵐ x ∂μF(i, a), x ∈ (M.domainOpens : Set E) :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  rwa [inter_eq_left.mpr hS.subset, inter_comm,
    ← Measure.restrict_restrict M.domainOpens.isOpen.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hmem] at htr

/-- The two cell traces of a global first-order Sobolev function agree almost everywhere
on a shared facet, for every finite exponent. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p) :
    tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[μF(i, a)]
      tr(j, b) (W1p.restrictL (M.cellOpen_le_domainOpens j) u) :=
  M.facetTrace_restrictL_ae_eq_of_closedInterior_faceOpposite_eq hp
    (by simp [← M.neighborFacet_eq_none_iff, h])
    (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h).symm u

/-- The weighted integral of the trace of a Sobolev function over an interior facet is the same
from both cells containing the facet. -/
theorem setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤) {i j : Fin M.numCells}
    {a b : Fin (n + 2)} (h : M.neighborFacet i a = some (j, b))
    (u : W1p μ M.domainOpens p) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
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

variable {m : ℕ}

/-- The trace of the outward normal derivative of a Sobolev function on each oriented
facet. The result is a surface Lᵖ class, independent of volume representatives. -/
noncomputable def normalDerivTrace (i : Fin M.numCells) (a : Fin (n + 2)) :
    Wkp μ M.domainOpens p (m + 2) →L[ℝ] Lp ℝ p μF(i, a) :=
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
    M.normalDerivTrace hp i a u = tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1) u))) := by
  rw [normalDerivTrace_apply, Simplex.normalDerivTrace_apply, Wkp.lineDerivL_restrictL,
    Wkp.firstOrder_restrictL]

/-- The outward normal derivative traces from neighbouring cells are opposite almost
everywhere on their common facet. -/
theorem normalDerivTrace_ae_eq_neg_of_neighborFacet_eq_some
    (h : M.neighborFacet i a = some (j, b)) (u : Wkp μ M.domainOpens p (m + 2)) :
    M.normalDerivTrace hp i a u =ᵐ[μF(i, a)] -(M.normalDerivTrace hp j b u : E → ℝ) := by
  rw [normalDerivTrace_eq_facetTrace_restrictL, normalDerivTrace_eq_facetTrace_restrictL]
  simp only [M.facetNormal_eq_neg_of_neighborFacet_eq_some h, Wkp.lineDerivL_neg_left,
    _root_.neg_apply, ← Wkp.firstOrderL_apply, map_neg]
  have he : μF(j, b) = μF(i, a) := by
    rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]
  refine (M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some hp h _).trans ?_
  filter_upwards [ae_mono he.ge (Lp.coeFn_neg (tr(j, b) (W1p.restrictL
    (M.cellOpen_le_domainOpens j) (Wkp.firstOrderL m
      (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1) u)))))] with x hx
  simp only [hx, Pi.neg_apply, neg_neg]

end TauCeti.SimplicialMesh
