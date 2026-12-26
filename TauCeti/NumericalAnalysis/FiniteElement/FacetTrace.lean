/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Locality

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
(`TauCeti.SimplicialMesh.SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero`).

For an interior facet indexed by its two orientations, the same comparison applies to
weak directional derivatives. The two outward normals are opposite, so the normal
derivative traces of a global Sobolev function of order at least two sum to zero.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 38.2 and Theorem 38.10.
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
  have hnull := SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero
    (M.sharesFacet_of_closedInterior_faceOpposite_eq hl)
  rw [Nat.add_sub_cancel, ← hl] at hnull
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell j).faceOpposite l).closedInterior, x ∈ M.domainOpens :=
    (ae_restrict_iff' ((M.cell j).faceOpposite l).isClosed_closedInterior.measurableSet).2
      (ae_subset.2 hnull)
  filter_upwards [hae, (ae_restrict_iff' M.domainOpens.isOpen.measurableSet).1 htr] with x hx h
  exact h hx

section OrientedFacets

variable (M : SimplicialMesh (n + 1))
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "μF(" i ", " a ")" =>
  Measure.restrict (μHE[n] : Measure E)
    (Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a))

variable {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure]
  (hp : p ≠ ∞)
  {i j : Fin M.numCells} {a b : Fin (n + 2)}

local notation "tr(" i ", " a ")" =>
  Affine.Simplex.facetTrace (μ := μ) (M.cell i) finrank_euclideanSpace_fin hp a

/-- On an interior facet, continuity on the open mesh domain suffices to identify the
trace from a cell with the continuous representative almost everywhere. -/
theorem facetTrace_restrictL_ae_eq_of_continuousOn (hi : ¬ M.IsBoundaryFacet i a)
    {u : W1p μ M.domainOpens p} {f : E → ℝ} (hf : ContinuousOn f M.domainOpens)
    (hu : W1p.value u =ᵐ[μ.restrict M.domainOpens] f) :
    tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[μF(i, a)] f := by
  refine ((M.cell i).coeFn_facetTrace finrank_euclideanSpace_fin hp a _).trans ?_
  have hle := (M.cell i).restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier
    finrank_euclideanSpace_fin a
  have hmem : ∀ᵐ x ∂μF(i, a), x ∈ (M.domainOpens : Set E) :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  have h := Measure.restrict_mono_measure hle (M.domainOpens : Set E)
  rw [Measure.restrict_eq_self_of_ae_mem hmem] at h
  refine ae_mono h (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn_inter
    hp _ _ M.domainOpens.isOpen (hf.mono inter_subset_right) ?_)
  exact Filter.EventuallyEq.trans
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u))
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hu)

/-- The two cell traces of a global first-order Sobolev function agree almost everywhere
on a shared facet, for every finite exponent. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p) :
    tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[μF(i, a)]
      tr(j, b) (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have htr := (M.cell i).facetTrace_restrictL_ae_eq_facetTrace_restrictL (M.cell j)
    finrank_euclideanSpace_fin hp (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h).symm
    (M.cellOpen_le_domainOpens i) (M.cellOpen_le_domainOpens j) u
  have hi : ¬ M.IsBoundaryFacet i a := by simp [← M.neighborFacet_eq_none_iff, h]
  have hmem : ∀ᵐ x ∂μF(i, a), x ∈ (M.domainOpens : Set E) :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at htr

variable {m : ℕ}

/-- The trace of the outward normal derivative of a Sobolev function on each oriented
facet. The result is a surface Lᵖ class, independent of volume representatives. -/
noncomputable def normalDerivTrace (i : Fin M.numCells) (a : Fin (n + 2)) :
    Wkp μ M.domainOpens p (m + 2) →L[ℝ] Lp ℝ p μF(i, a) :=
  (tr(i, a)).comp <| (Wkp.firstOrderL m).comp <|
    (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1)).comp
      (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2))

/-- Compute the normal derivative trace using the restriction to the open cell. -/
theorem normalDerivTrace_apply (i : Fin M.numCells) (a : Fin (n + 2))
    (u : Wkp μ M.domainOpens p (m + 2)) :
    M.normalDerivTrace hp i a u =
      tr(i, a) (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u))) := by
  simp only [normalDerivTrace, ContinuousLinearMap.comp_apply]
  rw [Wkp.firstOrderL_apply]

/-- The cell normal derivative trace can also be taken by differentiating on the
mesh domain before restricting to the cell. -/
theorem normalDerivTrace_eq_facetTrace_restrictL (u : Wkp μ M.domainOpens p (m + 2))
    (i : Fin M.numCells) (a : Fin (n + 2)) :
    M.normalDerivTrace hp i a u = tr(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i)
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1) u))) := by
  have hsub := M.cellOpen_le_domainOpens i
  rw [normalDerivTrace_apply]
  congr 1
  apply W1p.ext_value
  rw [W1p.value_restrictL, Wkp.value_firstOrder, Wkp.value_firstOrder]
  have h := (Wkp.hasWeakLineDerivOn_lineDerivL ((M.cell i).facetNormal a) (m + 1) u).mono hsub
  have he := Wkp.lineDerivL_eq_of_hasWeakLineDerivOn
    ((h.congr_ae (Wkp.value_restrictL_ae hsub _ u).symm).congr_ae_deriv
      (Wkp.value_restrictL_ae hsub _ _).symm)
  rw [he, Wkp.value_restrictL]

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

end OrientedFacets

end TauCeti.SimplicialMesh
