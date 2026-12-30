/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Cohomology.Twisted.TrivialRepresentation

/-!
# The Kronecker pairing for a contractible quotient cover

Let `p : E ⟶ B` be the quotient covering of a contractible space by a group `G`. The comparisons
of the homology and cohomology of `B` with those of `G` preserve evaluation. Thus we can evaluate a
group cohomology class on a bar cycle using the corresponding classes on the base.

The key is the duality of the chain and cochain comparisons
(`IsQuotientCoveringMap.singularCochainComplexIsoLinearYonedaObj_hom_eq_coinvariantsTensor`).
We apply `Rep.groupCohomologyKronecker_eq_resolution` to the singular resolution of `E`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapters III and V.
-/

public section

open CategoryTheory TauCeti HomologicalComplex

universe u

namespace IsQuotientCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  [ContractibleSpace E] (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]
  (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)

-- In the singular resolution, the comparison with values in Hom(k, N) is just
-- precomposition with the chain comparison.
private theorem comparison_dual :
    haveI := hG.toContinuousConstSMul
    haveI := hG.isCancelSMul
    let P := singularChainsResolution k E G
    let t := (hG.singularChainsRepCoinvariantsTensorIso k).hom
    (hG.singularCohomologyIsoGroupCohomology k N n).hom ≫
        groupCohomology.map (A := Rep.trivial k G N)
          (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n ≫
        (Rep.groupCohomologyIhomIso (Rep.trivial k G k) N n P).hom =
      homologyMap (K := ((singularChains k).obj B).linearYonedaObj k (ModuleCat.of k N))
        (L := (P.complex.coinvariantsTensorObj (Rep.trivial k G k)).linearYonedaObj k
          (ModuleCat.of k N))
        ((ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map t.op) n := by
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  let P := singularChainsResolution k E G
  let u := MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)
  have h := congrArg (homologyMap · n)
    (hG.singularCochainComplexIsoLinearYonedaObj_hom_eq_coinvariantsTensor k N)
  refine (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv _).mp ?_)
  rw [Rep.groupCohomologyIhomIso_inv, singularCohomologyIsoGroupCohomology_hom_eq, h]
  refine (Category.assoc _ _ _).trans ?_
  -- The dual functor lands in linearYonedaObj, and P.complex is singularChainsRep.
  -- Compose across those different presentations of the same complexes.
  refine (homologyMap_comp_assoc _ _ n _).trans (congrArg (_ ≫ ·) ?_)
  refine (homologyMap_comp_assoc _ _ n _).trans (congrArg (_ ≫ ·) ?_)
  refine (TauCeti.Rep.groupCohomologyIso_inv_naturality_assoc u.hom P n _).trans ?_
  have hu := ((groupCohomology.functor k G n).mapIso u).hom_inv_id
  exact (congrArg (_ ≫ ·) hu).trans (Category.comp_id _)

-- Specify the linear map codomain so simp indexes the pairing at N after carrier reduction.
/-- For a quotient covering with contractible total space, the comparisons with group
(co)homology identify evaluation of group cohomology with the singular Kronecker pairing. -/
@[simp]
theorem cohomologyEvaluation_singularCohomologyIsoGroupCohomology
    (α : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k N) n)
    (z : ((singularChains k).obj B).homology n) :
    DFunLike.coe (F := _ →ₗ[k] N)
        (groupCohomology.cohomologyEvaluation k G N n
          ((hG.singularCohomologyIsoGroupCohomology k N n).hom α)).hom
        ((hG.singularHomologyIsoGroupHomology k n).hom z) =
      B.singularKronecker k n α z := by
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  let P := singularChainsResolution k E G
  let e := hG.singularChainsRepCoinvariantsTensorIso k
  have h := ConcreteCategory.congr_hom (hG.comparison_dual k N n) α
  simp only [ModuleCat.comp_apply] at h
  rw [groupCohomology.cohomologyEvaluation_apply,
    Rep.groupCohomologyKronecker_eq_resolution _ _ _ P, h,
    singularHomologyIsoGroupHomology_hom_eq]
  -- The complex of the singular resolution is the complex in the chain comparison.
  erw [ModuleCat.comp_apply, ModuleCat.hom_inv_apply]
  have he := ConcreteCategory.congr_hom
    (ChainComplex.kronecker_naturality (k := k) (Y := ModuleCat.of k N) e.hom n α)
    (homologyMap e.inv n z)
  rw [ModuleCat.comp_apply] at he
  rw [TopCat.singularKronecker_def]
  exact he.trans (congrArg (ChainComplex.kronecker k ((singularChains k).obj B)
    (ModuleCat.of k N) n α) (ModuleCat.hom_inv_apply (homologyMapIso e n) z))

end IsQuotientCoveringMap
