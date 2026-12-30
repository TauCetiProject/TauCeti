/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.FirstHomology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.QuotientCovering

/-!
# Evaluating cohomology classes of a CW `K(G, 1)`

With trivial coefficients the comparisons with group homology and cohomology preserve
the Kronecker pairing in every degree. In degree one, let `χ : Additive G →+ N` be the
character of the group cohomology class corresponding to a singular class `α`.
For a loop `γ` with label `g`, we have `χ(g) = -⟨α, [γ]⟩`. The sign comes from the inverse
in `TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_loopClass` because the lift of
the loop from the base vertex in Milnor's model ends at its translate by `g⁻¹`.

## References

* A. Hatcher, *Algebraic Topology*, Sections 1.B and 3.H.
* K. S. Brown, *Cohomology of Groups*, Chapters III and V.
-/

public section

open CategoryTheory FundamentalGroup TauCeti.HurewiczOne

universe u

namespace TauCeti

-- Specify the linear map codomain so simp indexes the pairing at N, as it does after
-- reducing the carrier of ModuleCat.of k N.
/-- The canonical comparisons on Milnor's classifying space identify the group cohomology
pairing with the singular Kronecker pairing. -/
@[simp]
theorem cohomologyEvaluation_classifyingSpaceSingularCohomologyIsoGroupCohomology
    (k : Type u) [CommRing k] (G : Type u) [Group G] (N : Type u) [AddCommGroup N]
    [Module k N] (n : ℕ)
    (β : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k N) n)
    (z : ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) :
    DFunLike.coe (F := _ →ₗ[k] N)
        (groupCohomology.cohomologyEvaluation k G N n
          ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G N n).hom β)).hom
        ((classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom z) =
      (TopCat.of (classifyingSpace G)).singularKronecker k n β z := by
  rw [classifyingSpaceSingularCohomologyIsoGroupCohomology_def,
    classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology,
    IsQuotientCoveringMap.cohomologyEvaluation_singularCohomologyIsoGroupCohomology]

namespace IsAspherical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G) (k : Type u) [CommRing k] (N : Type u)
  [AddCommGroup N] [Module k N]

/-- **The comparisons preserve the Kronecker pairing.** Evaluating the image of a cohomology
class on the image of a homology class gives their original pairing on `X`. -/
@[simp]
theorem cohomologyEvaluation_singularCohomologyIsoGroupCohomology (n : ℕ)
    (α : (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k N) n)
    (z : ((singularChains k).obj (TopCat.of X)).homology n) :
    DFunLike.coe (F := _ →ₗ[k] N)
        (groupCohomology.cohomologyEvaluation k G N n
          ((hX.singularCohomologyIsoGroupCohomology Ψ k N n).hom α)).hom
        ((hX.singularHomologyIsoGroupHomology Ψ k n).hom z) =
      (TopCat.of X).singularKronecker k n α z := by
  let c := (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
  have hc := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcΨ := classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ
  -- Write α as a pullback from Milnor's model.
  let e := (hX.classifyingSpaceHomotopyEquiv Ψ).singularCohomologyIso
    (ModuleCat.of k k) k (ModuleCat.of k N) n
  obtain ⟨β, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance α
  rw [ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom,
    ← ModuleCat.comp_apply _ (hX.singularCohomologyIsoGroupCohomology Ψ k N n).hom,
    hX.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom Ψ k N n hc hcΨ]
  rw [hX.singularHomologyIsoGroupHomology_hom_eq Ψ k n hc hcΨ, ModuleCat.comp_apply,
    TopCat.singularKronecker_naturality]
  -- The argument z is expressed in the homology of singularChains.
  erw [ModuleCat.comp_apply]
  -- The singular homology functor acts by the homology map of singular chains.
  exact cohomologyEvaluation_classifyingSpaceSingularCohomologyIsoGroupCohomology k G N n β
    (HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom c)) n z)

/-- **The sign in first cohomology.** The character of the comparison class, evaluated
at the label of a based loop, is the negative of the evaluation on the loop. -/
@[simp↓]
theorem H1IsoOfIsTrivial_singularCohomologyIsoGroupCohomology_hom
    (α : (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k N) 1)
    (γ : Path x x) :
    (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k G N)).hom
        ((hX.singularCohomologyIsoGroupCohomology Ψ k N 1).hom α)
        (Additive.ofMul (Ψ (fromPath (.mk γ)))) =
      -(TopCat.of X).singularKronecker k 1 α
        (H₁AddEquivHomology k (TopCat.of X) (loopClass k γ)) := by
  have h := hX.cohomologyEvaluation_singularCohomologyIsoGroupCohomology Ψ k N 1 α
    (H₁AddEquivHomology k (TopCat.of X) (loopClass k γ))
  rw [singularHomologyIsoGroupHomology_hom_loopClass_eq_neg, map_neg,
    groupCohomology.cohomologyEvaluation_H1π_single, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

end IsAspherical

end TauCeti
