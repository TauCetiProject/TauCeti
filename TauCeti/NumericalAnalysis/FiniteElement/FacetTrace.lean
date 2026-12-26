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
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE

/-!
# Matching Sobolev traces on a simplicial mesh

A global Sobolev function has the same trace from both sides of each interior facet.
Consequently the traces of its outward normal derivatives have opposite signs when
the function has two weak derivatives. These identities allow the interior penalty
method to use a single trace on each facet without requiring a continuous representative.

The mesh domain need not be Lipschitz. For functions smooth in the open domain, trace
locality suffices because almost every point of a shared facet is interior. The result
then extends by Meyers–Serrin density on the open domain.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 38.2 and Theorem 38.10.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1))
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "μF(" i ", " a ")" =>
  Measure.restrict (μHE[n] : Measure E)
    (Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a))

variable {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : p ≠ ∞)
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
  have he : μF(j, b) = μF(i, a) := by
    rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]
  let T (l : Fin M.numCells) (c : Fin (n + 2)) :=
    (tr(l, c)).comp (W1p.restrictL (M.cellOpen_le_domainOpens l))
  let S := (Lp.ofMeasureLE he.ge).comp (T j b)
  suffices T i a u = S u by
    exact (congrArg (fun v : Lp ℝ p μF(i, a) ↦ (v : E → ℝ)) this).eventuallyEq.trans
      (Lp.coeFn_ofMeasureLE he.ge (T j b u))
  refine closure_minimal ?_ (isClosed_eq (T i a).continuous S.continuous)
    (Wkp.dense_contDiffOn_representatives hp 1 u)
  rintro w ⟨f, hf, hw⟩
  rw [Wkp.value_one w] at hw
  have hi : ¬ M.IsBoundaryFacet i a := by simp [← M.neighborFacet_eq_none_iff, h]
  have hj : ¬ M.IsBoundaryFacet j b := by
    simp [← M.neighborFacet_eq_none_iff, M.neighborFacet_eq_some_symm h]
  have ht := M.facetTrace_restrictL_ae_eq_of_continuousOn hp hi hf.continuousOn hw
  have ht' := M.facetTrace_restrictL_ae_eq_of_continuousOn hp hj hf.continuousOn hw
  exact Lp.ext (ht.trans ((Lp.coeFn_ofMeasureLE he.ge (T j b w)).trans (ae_mono he.ge ht')).symm)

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

end TauCeti.SimplicialMesh
