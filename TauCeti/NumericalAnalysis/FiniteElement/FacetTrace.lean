/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Restriction
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Analysis.Calculus.BumpFunction.AEEq
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Sobolev traces across shared facets

The restrictions of a single Sobolev function to two neighbouring cells have the same
trace almost everywhere on their common facet. Consequently the two outward normal
derivative traces of a second-order Sobolev function are opposite. These are the
cancellation laws for the jump and flux terms in the symmetric interior penalty method.

Only the individual cells need a trace theorem. Smooth cutoffs supported inside the mesh
domain suffice to identify the two traces, since the part of a shared facet on the
boundary has surface measure zero.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 38.2 and Theorem 38.10, pp. 201–206.
-/

public section

open MeasureTheory Set
open scoped ENNReal ContDiff Gradient

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1))
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "μF(" i ", " a ")" =>
  Measure.restrict (μHE[n] : Measure E)
    (Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a))

variable {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {i j : Fin M.numCells} {a b : Fin (n + 2)}
local notation "tr(" i ", " a ", " hp ")" =>
  ContinuousLinearMap.comp (Affine.Simplex.facetTrace (μ := μ) (M.cell i)
    finrank_euclideanSpace_fin hp a) (W1p.restrictL (M.cellOpen_le_domainOpens i))

private theorem facetTrace_ae_eq_of_mem_w1p0Submodule (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) {u : W1p μ M.domainOpens p}
    (hu : u ∈ w1p0Submodule μ M.domainOpens p) :
    tr(i, a, hp) u =ᵐ[μF(i, a)] tr(j, b, hp) u := by
  have hμ : μF(i, a) ≤ μF(j, b) := by
    rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]
  -- Compare both continuous maps in the same Lᵖ space.
  let T : Lp ℝ p μF(j, b) →L[ℝ] Lp ℝ p μF(i, a) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (hμ.trans_eq (one_smul _ _).symm)
  have hT (v : Lp ℝ p μF(j, b)) : T v =ᵐ[μF(i, a)] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  suffices tr(i, a, hp) u = T (tr(j, b, hp) u) by rw [this]; exact hT _
  refine w1p0Submodule_subset_of_isClosed
    (isClosed_eq (tr(i, a, hp)).continuous
      (T.continuous.comp (tr(j, b, hp)).continuous)) ?_ hu
  intro φ
  have ht (l : Fin M.numCells) (c : Fin (n + 2)) :=
    (M.cell l).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp c
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := μ)
        (M.cellOpen_le_domainOpens l) φ)
  exact Lp.ext ((ht i a).trans ((hT _).trans (ae_mono hμ (ht j b))).symm)

/-- Across a shared facet the cell traces of a global `W^{1,p}` function agree for
surface-almost every point, for every finite `p ≥ 1`. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) (u : W1p μ M.domainOpens p) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) u) =ᵐ[μF(i, a)]
    (M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) u) := by
  have hi : ¬M.IsBoundaryFacet i a := by rw [← M.neighborFacet_eq_none_iff, h]; simp
  have hae : ∀ᵐ x ∂μF(i, a), x ∈ (M.domainOpens : Set E) :=
    M.ae_mem_domainOpens_of_not_isBoundaryFacet hi
  have hμ : μF(i, a) ≤ μF(j, b) := by
    rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]
  suffices tr(i, a, hp) u =ᵐ[μF(i, a).restrict M.domainOpens] tr(j, b, hp) u by
    rw [Measure.restrict_eq_self_of_ae_mem hae] at this
    exact this
  refine M.domainOpens.isOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hc hs ↦ ?_
  obtain ⟨C, hC, hval, hgrad⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  let v : W1p μ M.domainOpens p :=
    W1p.contDiffSMul ψ hψ hC (fun x _ ↦ hval x) (fun x _ ↦ hgrad x) u
  have hv : v ∈ w1p0Submodule μ M.domainOpens p :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport hp hψ hC _ _ hc hs u
  have hmul (l : Fin M.numCells) (c : Fin (n + 2)) :
      tr(l, c, hp) v =ᵐ[μF(l, c)] fun x ↦ ψ x • tr(l, c, hp) u x := by
    let K := M.cell l
    simp only [ContinuousLinearMap.comp_apply, v, W1p.restrictL_contDiffSMul, smul_eq_mul]
    refine (K.coeFn_facetTrace finrank_euclideanSpace_fin hp c _).trans ?_
    refine Filter.EventuallyEq.trans (ae_mono
      (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier finrank_euclideanSpace_fin c)
      (W1p.frontierTraceOfIsLipschitzDomain_contDiffSMul_ae hp _ _ hψ hC _ _ _)) ?_
    exact Filter.EventuallyEq.rfl.mul (K.coeFn_facetTrace finrank_euclideanSpace_fin hp c _).symm
  exact (hmul i a).symm.trans ((M.facetTrace_ae_eq_of_mem_w1p0Submodule hp h hv).trans
    (ae_mono hμ (hmul j b)))

/-- Outward normal derivative traces of the two cell restrictions of a global
`W^{m+2,p}` function are opposite almost everywhere on a shared facet. -/
theorem facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    (h : M.neighborFacet i a = some (j, b)) {m : ℕ} (u : Wkp μ M.domainOpens p (m + 2)) :
    (M.cell i).facetTrace (μ := μ) finrank_euclideanSpace_fin hp a
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell i).facetNormal a) (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u))) =ᵐ[μF(i, a)]
    -⇑((M.cell j).facetTrace (μ := μ) finrank_euclideanSpace_fin hp b
      (Wkp.firstOrder m (Wkp.lineDerivL ((M.cell j).facetNormal b) (m + 1)
        (Wkp.restrictL (M.cellOpen_le_domainOpens j) (m + 2) u)))) := by
  have hn := M.facetNormal_eq_neg_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  rw [hn, Wkp.lineDerivL_neg_left, neg_apply, ← Wkp.firstOrderL_apply, map_neg, map_neg]
  refine (Lp.coeFn_neg _).trans (Filter.EventuallyEq.neg ?_)
  have hres (l : Fin M.numCells) (v : E) :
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
