/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport

/-!
# Degreewise extension of scalars on module cochain complexes

For a homomorphism `f : R →+* S` of commutative rings, `TauCeti.complexBaseChange f` applies
`ModuleCat.extendScalars f` degreewise to cochain complexes of `R`-modules. Composing it with
degreewise restriction of scalars identifies naturally with left tensoring by `S` concentrated in
degree `0` (`TauCeti.complexBaseChangeCompRestrictScalarsIso`).

This provides the complex-level functor derived to `- ⊗^L_R S` on unbounded derived categories:
since degreewise restriction of scalars preserves and reflects quasi-isomorphisms,
`TauCeti.complexBaseChangeCompRestrictScalarsIso` reduces preservation of quasi-isomorphisms
between K-flat complexes by `TauCeti.complexBaseChange f` to left tensoring with `S[0]`.

The units of the adjunctions between degreewise extension and restriction of scalars are compatible
with composites (`TauCeti.complexBaseChange_unit_app_comp`) and with the identity
(`TauCeti.complexBaseChange_unit_app_id`).
-/

public section

universe u

noncomputable section

open CategoryTheory HomologicalComplex
open scoped MonoidalCategory

namespace TauCeti

/-- Ordinary extension of scalars along `f : R →+* S` applied degreewise to cochain complexes. -/
abbrev complexBaseChange {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} S) ℤ :=
  (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Natural isomorphism identifying degreewise scalar extension along `f : R →+* S` followed by
degreewise scalar restriction with left tensoring by
`(ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat S))` concentrated in degree `0`. -/
def complexBaseChangeCompRestrictScalarsIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    complexBaseChange f ⋙
      (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (ComplexShape.up ℤ) ≅
    (MonoidalCategory.curriedTensor (ModuleCat.{u} R)).mapBifunctorLeft
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))) :=
  Functor.mapHomologicalComplexCompIso
      (ModuleCat.extendScalarsCompRestrictScalarsIso f) (ComplexShape.up ℤ) ≪≫
    ((MonoidalCategory.curriedTensor (ModuleCat.{u} R)).mapBifunctorSingleRowZeroNatIso
      ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).symm

/-- In degree `j`, the forward comparison `complexBaseChangeCompRestrictScalarsIso` applies
`ModuleCat.extendScalarsCompRestrictScalarsIso` and includes the degree-`(0, j)` summand. -/
@[reassoc, simp]
theorem complexBaseChangeCompRestrictScalarsIso_hom_app_f
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) :
    ((complexBaseChangeCompRestrictScalarsIso f).hom.app K).f j =
      (ModuleCat.extendScalarsCompRestrictScalarsIso f).hom.app (K.X j) ≫
        ((singleObjXSelf (ComplexShape.up ℤ) 0
          ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).inv ▷ K.X j) ≫
        ιMapBifunctor
          ((single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
            ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))))
          K (MonoidalCategory.curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) 0 j j
          (zero_add j) := by
  simp [complexBaseChangeCompRestrictScalarsIso]

/-- On the degree-`(0, j)` summand, the inverse comparison `complexBaseChangeCompRestrictScalarsIso`
identifies the degree-`0` term of the single complex on the left factor via `singleObjXSelf` and
applies `(ModuleCat.extendScalarsCompRestrictScalarsIso f).inv`. -/
@[reassoc (attr := simp), simp]
theorem ι_complexBaseChangeCompRestrictScalarsIso_inv_app_f
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) :
    ιMapBifunctor
        ((single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
          ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))))
        K (MonoidalCategory.curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) 0 j j
        (zero_add j) ≫
      ((complexBaseChangeCompRestrictScalarsIso f).inv.app K).f j =
    ((singleObjXSelf (ComplexShape.up ℤ) 0
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).hom ▷ K.X j) ≫
      (ModuleCat.extendScalarsCompRestrictScalarsIso f).inv.app (K.X j) := by
  simp [complexBaseChangeCompRestrictScalarsIso]

/-- On complexes, the unit along `g.comp f` followed by the comparison of extensions of scalars is
the unit along `f` followed by the image of the unit along `g`, up to the comparison of restrictions
of scalars. -/
theorem complexBaseChange_unit_app_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (((ModuleCat.extendRestrictScalarsAdj (g.comp f)).mapHomologicalComplex (.up ℤ)).unit.app K ≫
        ((ModuleCat.restrictScalars (g.comp f)).mapHomologicalComplex (.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso
            (ModuleCat.extendScalarsComp f g).symm (.up ℤ)).inv.app K)) ≫
      (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsComp f g).hom (.up ℤ)).app _ =
        ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).unit.app K ≫
          ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).map
            (((ModuleCat.extendRestrictScalarsAdj g).mapHomologicalComplex (.up ℤ)).unit.app
              ((complexBaseChange f).obj K)) := by
  ext n : 1
  have h : (ModuleCat.extendRestrictScalarsAdj (g.comp f)).unit.app (K.X n) ≫
      (ModuleCat.restrictScalars (g.comp f)).map
        ((ModuleCat.extendScalarsComp f g).hom.app (K.X n)) =
      (ModuleCat.extendRestrictScalarsAdj f).unit.app (K.X n) ≫
        (ModuleCat.restrictScalars f).map ((ModuleCat.extendRestrictScalarsAdj g).unit.app
          ((ModuleCat.extendScalars f).obj (K.X n))) ≫
        (ModuleCat.restrictScalarsComp f g).inv.app _ :=
    (Adjunction.homEquiv_unit ..).symm.trans (ModuleCat.homEquiv_extendScalarsComp f g (K.X n))
  simp only [HomologicalComplex.comp_f, Adjunction.mapHomologicalComplex_unit_app_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Iso.symm_inv, NatTrans.mapHomologicalComplex_app_f, Category.assoc]
  rw [reassoc_of% h]
  simp

/-- On complexes, the unit along the identity of `R` followed by the identification of extension of
scalars along it with the identity functor is the identification for restriction of scalars. -/
theorem complexBaseChange_unit_app_id {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj (RingHom.id R)).mapHomologicalComplex
          (.up ℤ)).unit.app K ≫ ((ModuleCat.restrictScalars (RingHom.id R)).mapHomologicalComplex
        (.up ℤ)).map ((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsId R).hom
          (.up ℤ)).app K) =
      (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId R).inv (.up ℤ)).app K := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, Adjunction.mapHomologicalComplex_unit_app_f,
    Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f]
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (ModuleCat.homEquiv_extendScalarsId (K.X n))

end TauCeti
