/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.GroupCohomology
import TauCeti.CategoryTheory.Monoidal.Closed.Unit

/-!
# Trivial coefficients in the cohomology comparison for a quotient cover

For a quotient covering map `p : E ⟶ B` with contractible total space, the ordinary and twisted
comparisons with group cohomology agree when the twisting representation is the trivial module
`k`. On the base, the associated local system is canonically constant. On the group side,
`MonoidalClosed.unitIsoSelf` identifies `Homₖ(k, N)` with `N` by evaluation at one.

Already on cochains, currying a functional on tensor coinvariants and evaluating at one amounts
to pulling a cochain back along `p`. This uses the chain comparison
`IsQuotientCoveringMap.singularChainsRepCoinvariantsTensorIso_hom_eq_twisted` and the tensor
adjunction `Rep.coinvariantsTensorHomLinearEquiv`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H, Example 3H.1.
* K. S. Brown, *Cohomology of Groups*, Chapter III, Section 1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace IsQuotientCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k] (N : Type u)
  [AddCommGroup N] [Module k N]

/-- Pullback of a cochain along the covering map is dual to the chain comparison for tensor
coinvariants, followed by currying and evaluation at one. -/
theorem singularCochainComplexIsoLinearYonedaObj_hom_eq_coinvariantsTensor :
    haveI := hG.toContinuousConstSMul
    (hG.singularCochainComplexIsoLinearYonedaObj k N).hom =
      (ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
          (hG.singularChainsRepCoinvariantsTensorIso k).hom.op ≫
        ((singularChainsRep k E G).coinvariantsTensorObjLinearYonedaObjIso
          (Rep.trivial k G k) N).hom ≫
        (singularChainsRep k E G).linearYonedaObjMap k
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).hom := by
  have := hG.toContinuousConstSMul
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun c ↦ ?_
  refine (hG.singularCochainComplexIsoLinearYonedaObj_hom_f_hom_apply k N n f c).trans ?_
  have h := hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk k n 1 c
  rw [one_smul] at h
  let g := (hG.singularChainsRepCoinvariantsTensorIso k).hom.f n ≫ f
  let P := singularChainsRep k E G
  let e := P.coinvariantsTensorObjLinearYonedaObjIso (Rep.trivial k G k) N
  refine (congrArg f.hom h.symm).trans ?_
  refine (Rep.coinvariantsTensorHomLinearEquiv_apply_hom_apply_apply
    (A := Rep.trivial k G k) (N := N) (X := P.X n) g c 1).symm.trans ?_
  have he := P.coinvariantsTensorObjLinearYonedaObjIso_hom_f_apply (Rep.trivial k G k) N n g
  have hm := P.linearYonedaObjMap_f_hom_apply k
    (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).hom n (e.hom.f n g)
  refine Eq.trans ?_ (congrArg (fun x ↦ x.hom c) hm).symm
  -- The inverse left unitor inserts 1, so evaluation reads the curried functional at 1.
  rw [← he, MonoidalClosed.unitIsoSelf_hom]
  rfl

/-- For a contractible free cover, ordinary cohomology compares to group cohomology by passing
to the associated system of the trivial representation, applying the twisted comparison and
evaluating `Homₖ(k, N)` at one. -/
theorem singularCohomologyIsoGroupCohomology_hom_eq_twisted [ContractibleSpace E] (n : ℕ) :
    (hG.singularCohomologyIsoGroupCohomology k N n).hom =
      (twistedCohomologyConstantIso k (ModuleCat.of k N) B (ModuleCat.of k k) n).inv ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (hG.associatedLocalSystemTrivialIso k k).hom n ≫
        (hG.twistedCohomologyIsoGroupCohomology k (Rep.trivial k G k) N n).hom ≫
        groupCohomology.map (MonoidHom.id G)
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).hom n := by
  have := hG.toContinuousConstSMul
  have := hG.isCancelSMul
  -- Dualize the factorization of the chain comparison and take cohomology.
  have h := hG.singularCochainComplexIsoLinearYonedaObj_hom_eq_coinvariantsTensor k N
  rw [hG.singularChainsRepCoinvariantsTensorIso_hom_eq_twisted k] at h
  have hh := congrArg (HomologicalComplex.homologyMap · n) h
  simp only [op_comp, Functor.map_comp, Category.assoc] at hh
  rw [singularCohomologyIsoGroupCohomology_hom_eq, hh,
    twistedCohomologyIsoGroupCohomology_hom_eq, Rep.groupCohomologyIhomIso_inv,
    twistedCohomologyConstantIso_inv, twistedCochainComplexConstantIso_inv]
  -- The dual functor lands in linearYonedaObj and the resolution has complex
  -- singularChainsRep by definition. Match the composition laws across these presentations.
  erw [Category.assoc, Category.assoc]
  iterate 4
    refine (HomologicalComplex.homologyMap_comp_assoc _ _ n _).trans ?_
    refine congrArg (_ ≫ ·) ?_
  exact TauCeti.Rep.groupCohomologyIso_inv_naturality _ (singularChainsResolution k E G) n

/-- The inverse twisted comparison for the trivial module, read in ordinary cohomology,
is evaluation at one on group cohomology followed by the inverse ordinary comparison. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_trivial_inv [ContractibleSpace E] (n : ℕ) :
    (hG.twistedCohomologyIsoGroupCohomology k (Rep.trivial k G k) N n).inv ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (hG.associatedLocalSystemTrivialIso k k).inv n ≫
        (twistedCohomologyConstantIso k (ModuleCat.of k N) B (ModuleCat.of k k) n).hom =
      groupCohomology.map (MonoidHom.id G)
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).hom n ≫
        (hG.singularCohomologyIsoGroupCohomology k N n).inv := by
  rw [Iso.eq_comp_inv, hG.singularCohomologyIsoGroupCohomology_hom_eq_twisted k N n]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← twistedCohomologyCoefficientMap_comp_assoc,
    Iso.hom_inv_id, twistedCohomologyCoefficientMap_id, Category.id_comp, Iso.inv_hom_id_assoc]

end IsQuotientCoveringMap
