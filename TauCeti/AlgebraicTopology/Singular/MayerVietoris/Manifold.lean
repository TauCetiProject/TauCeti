/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Subcomplex
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Geometry.Manifold.MayerVietoris

/-!
# Comparing a subcomplex of singular simplices with all of them, on a manifold

Let `S` be an affinely stable subcomplex of the singular simplicial set of a manifold `M`, such as
the smooth singular simplices, or the Lipschitz singular simplices for a Riemannian distance. This
file proves that the chains of the simplices in `S` include into singular chains by a
quasi-isomorphism over every open set of `M`, as soon as they do so over the nonempty open sets
which lie in the domain of an extended chart and have convex image under it. On such a set the
comparison is usually checked by a contraction along straight lines in the chart.

The proof is Mayer–Vietoris induction over convex chart domains
(`TauCeti.mayerVietoris_induction_extChartAt`), with the steps for the union of two open sets and
for countable disjoint unions from `TauCeti.AlgebraicTopology.Singular.MayerVietoris.Subcomplex`.

## Main results

* `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_extChartAt`: the comparison over all
  open sets, from the open sets with convex image in a chart.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, proof of Theorem 18.7.
-/

public section

open CategoryTheory Limits Set TopologicalSpace TopCat

universe u v w

namespace TauCeti

/-- **From convex chart domains to all open sets.** Let `M` be a second-countable locally compact
Hausdorff charted space and `S` an affinely stable subcomplex of its singular simplices. If the
chains of the simplices in `S` include into singular chains by a quasi-isomorphism over the nonempty
open sets in the domain of an extended chart whose image under it is convex, then they do so over
every open set. -/
theorem quasiIso_chainComplexMap_preimage_subtypeVal_ι_of_extChartAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
    [HasExactColimitsOfShape (Discrete ℕ) C] (R : C) (S : (toSSet.obj (of M)).Subcomplex)
    [S.IsAffineStable]
    (h : ∀ (x : M) (U : Opens M), (U : Set M) ⊆ (extChartAt I x).source →
      Convex ℝ (extChartAt I x '' U) → (U : Set M).Nonempty → QuasiIso (SSet.chainComplexMap
        (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R))
    (U : Opens M) :
    QuasiIso (SSet.chainComplexMap
      (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R) := by
  refine mayerVietoris_induction_extChartAt I (fun U : Opens M ↦ QuasiIso (SSet.chainComplexMap
    (S.preimage (toSSet.map (ofHom (ContinuousMap.subtypeVal (U : Set M))))).ι R)) ?_
    (fun x C U _ hC hCt hU hne ↦ ?_) (quasiIso_chainComplexMap_preimage_subtypeVal_ι_sup R S)
    (fun s hs ↦ quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup_nat R S s fun i j ↦ hs i j) U
  · have : IsEmpty (of ((⊥ : Opens M) : Set M)) := Subtype.isEmpty_false
    exact quasiIso_chainComplexMap_ι_of_isEmpty R _
  · rw [← extChartAt_source I] at hU
    refine h x U (hU.trans_subset inter_subset_left) ?_ hne
    -- The image of the chart domain defined by `C` is the convex set `C ∩ range I`.
    have himage : extChartAt I x '' U = C ∩ range I := by
      rw [hU, image_inter_preimage, (extChartAt I x).image_source_eq_target]
      exact Subset.antisymm (fun y hy ↦ ⟨hy.2, extChartAt_target_subset_range x hy.1⟩)
        fun y hy ↦ ⟨hCt hy, hy.1⟩
    rw [himage]
    exact hC.inter I.convex_range

end TauCeti
