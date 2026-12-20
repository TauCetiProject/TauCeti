/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.DifferenceConnection.PoleFree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Affine equivalence for pole-free relative difference connections

A pole-free relative difference connection (`I = ⊤`) on a scheme `(X, σ)` consists of a finite
locally free `𝒪_X`-module `E` together with a global isomorphism `A : E ≅ σ^* E`. We extract
and reconstruct this isomorphism using the API of `DifferenceConnection.PoleFree`.

Over an affine scheme `Spec R` with `σ : R ⟶ R`, we construct the equivalence
`affineEquivalence σ` between pole-free relative difference connections on `(Spec R, Spec σ)` and
finite projective linearized Frobenius modules over `(R, σ)`, sending `A` to the inverse of the
linearization `L`, together with its base-change compatibility along any intertwining ring map
`f : R ⟶ S` (`affineEquivalencePullbackIso`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 and Corollary II.5.5.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

noncomputable section

/-- The affine base-change comparison for the global sections of finite locally free sheaves. -/
private def moduleSpecΓPullbackFiniteLocallyFreeIso {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor) ⋙
        ModuleCat.extendScalars f.hom ≅
      (FiniteLocallyFreeSheaf.pullback (Spec.map f) ⋙
        (Scheme.Modules.isFiniteLocallyFree (Spec S)).ι) ⋙ moduleSpecΓFunctor :=
  (NatIso.ofComponents
    (G := ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙
      Scheme.Modules.pullback (Spec.map f)) ⋙ moduleSpecΓFunctor)
    (fun E ↦ f.moduleSpecΓPullbackIso E.obj) fun {E F} g ↦ by
      simpa only [Functor.comp_map, ObjectProperty.ι_map,
        CommRingCat.Hom.moduleSpecΓPullbackIso_hom] using f.moduleSpecΓPullback.naturality g.hom) ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso (Spec.map f)).symm moduleSpecΓFunctor

private lemma moduleSpecΓPullbackFiniteLocallyFreeIso_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).app E =
      f.moduleSpecΓPullbackIso E.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj (Spec.map f) E).symm) := by
  ext1
  simp only [moduleSpecΓPullbackFiniteLocallyFreeIso, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, pullbackCompιIso_inv_app,
    Functor.mapIso_hom, eqToIso.hom]

section Affine

variable {R : CommRingCat.{u}} (σ : R ⟶ R)

-- Exposed so carrier and morphism projections reduce in the statements below.
/-- The forward functor from pole-free relative difference connections on `(Spec R, Spec σ)` to
finite projective linearized Frobenius modules over `(R, σ)`, taking global sections and setting
the linearization to `moduleSpecΓPullbackIso σ ≪≫ Γ(A⁻¹)`. -/
@[expose]
def affineToFrobeniusModule :
    RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) ⥤
      (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory where
  obj E :=
    ⟨{ carrier := moduleSpecΓFunctor.obj E.sheaf.obj
       linearization :=
         σ.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
           moduleSpecΓFunctor.mapIso
             (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≪≫
               (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso E.globalIso.symm) },
      FrobeniusModuleCat.isFiniteProjective_iff.mpr
        (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E.sheaf)⟩
  map {E F} f := ObjectProperty.homMk <| FrobeniusModuleCat.homMk
    (moduleSpecΓFunctor.map f.hom.hom.hom) <| by
      have hnat := (moduleSpecΓPullbackFiniteLocallyFreeIso σ).hom.naturality f.hom.hom
      simp only [Functor.comp_map, ObjectProperty.ι_map, ← Iso.app_hom,
        moduleSpecΓPullbackFiniteLocallyFreeIso_app, Iso.trans_hom, Functor.mapIso_hom,
        eqToIso.hom] at hnat
      have hgi := congrArg (fun k :
          (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).obj E.sheaf ⟶ F.sheaf ↦ k.hom)
        (CommSq.mk (comm_globalIso f)).horiz_inv.w
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map,
        eqToIso.hom, Functor.map_comp, Category.assoc]
      rw [reassoc_of% hnat]
      simpa only [Category.assoc, Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
        using congrArg (fun k ↦ (σ.moduleSpecΓPullbackIso E.sheaf.obj).hom ≫
          moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫ k))
          hgi.symm
  map_id _ := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans (moduleSpecΓFunctor.map_id _)
  map_comp f g := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans <|
      (moduleSpecΓFunctor.map_comp f.hom.hom.hom g.hom.hom.hom).trans (by
        rw [ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
          ObjectProperty.homMk_hom, ObjectProperty.homMk_hom,
          FrobeniusModuleCat.homMk_hom_f, FrobeniusModuleCat.homMk_hom_f])

@[simp]
lemma affineToFrobeniusModule_obj_linearization
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ).obj E).obj.linearization =
      σ.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        moduleSpecΓFunctor.mapIso
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso E.globalIso.symm) := (rfl)

/-- Action of the Frobenius operator on `(affineToFrobeniusModule σ).obj E`: it pulls a global
section back along `Spec σ` and applies the inverse of the global connection isomorphism. -/
theorem affineToFrobeniusModule_obj_frobenius
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData))
    (m : moduleSpecΓFunctor.obj E.sheaf.obj) :
    ((affineToFrobeniusModule σ).obj E).obj.frobenius m =
      moduleSpecΓFunctor.map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
          E.globalIso.inv.hom)
        ((Spec.map σ).pullbackSections E.sheaf.obj ⊤ m) := by
  let a := moduleSpecΓFunctor.map
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
      E.globalIso.inv.hom)
  refine (FrobeniusModuleCat.frobenius_apply ((affineToFrobeniusModule σ).obj E).obj m).trans ?_
  refine (ModuleCat.comp_apply (σ.moduleSpecΓPullbackIso E.sheaf.obj).hom a _).trans ?_
  exact congrArg a (CommRingCat.Hom.moduleSpecΓPullbackIso_hom_one_tmul σ E.sheaf.obj m)

-- Exposed so sheaf projections reduce in the equivalence proofs below.
/-- The quasi-inverse functor sending a finite projective linearized Frobenius module `(M, L)` over
`(R, σ)` to the associated sheaf `M~` with connection isomorphism induced by `L⁻¹`. -/
@[expose]
def frobeniusModuleToAffine :
    (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory ⥤
      RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) where
  obj M :=
    let hM : Scheme.Modules.isFiniteLocallyFree (Spec R) ((tilde.functor R).obj M.obj.carrier) :=
      (isFiniteLocallyFree_tilde_iff M.obj.carrier).mpr
        (FrobeniusModuleCat.isFiniteProjective_iff.mp M.property)
    let E : FiniteLocallyFreeSheaf (Spec R) := ⟨(tilde.functor R).obj M.obj.carrier, hM⟩
    ofGlobalIso E <|
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec R))
        ((tilde.functor R).mapIso M.obj.linearization.symm ≪≫
          (tildeFunctorCompPullbackIso σ).symm.app M.obj.carrier ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E).symm)
  map {M N} φ :=
    homMkOfGlobalIso (ObjectProperty.homMk ((tilde.functor R).map φ.hom.hom.f)) <| by
      apply ObjectProperty.hom_ext
      have hlin :
          M.obj.linearization.inv ≫ (ModuleCat.extendScalars σ.hom).map φ.hom.hom.f =
            φ.hom.hom.f ≫ N.obj.linearization.inv := by
        exact (CommSq.mk
          (FrobeniusModuleCat.map_hom_f_comp_linearization_hom φ.hom)).vert_inv.w.symm
      have hnat := (tildeFunctorCompPullbackIso σ).inv.naturality φ.hom.hom.f
      dsimp only [Functor.comp_map] at hnat
      rw [globalIso_ofGlobalIso, globalIso_ofGlobalIso]
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
        eqToIso.hom, FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← reassoc_of% hnat, ← Category.assoc, ← Functor.map_comp, hlin, Functor.map_comp,
        Category.assoc]
  map_id M := hom_ext <| ObjectProperty.hom_ext _ <| (tilde.functor R).map_id M.obj.carrier
  map_comp f g := hom_ext <| ObjectProperty.hom_ext _ <|
    (tilde.functor R).map_comp f.hom.hom.f g.hom.hom.f

@[simp]
lemma affineToFrobeniusModule_obj_carrier
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ).obj E).obj.carrier = moduleSpecΓFunctor.obj E.sheaf.obj := (rfl)

@[simp]
lemma affineToFrobeniusModule_map_hom_hom_f
    {E F : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)} (g : E ⟶ F) :
    ((affineToFrobeniusModule σ).map g).hom.hom.f = moduleSpecΓFunctor.map g.hom.hom.hom :=
  FrobeniusModuleCat.homMk_hom_f _ _

@[simp]
lemma frobeniusModuleToAffine_obj_sheaf_obj
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((frobeniusModuleToAffine σ).obj M).sheaf.obj = (tilde.functor R).obj M.obj.carrier := (rfl)

@[simp]
lemma frobeniusModuleToAffine_map_hom_hom_hom
    {M N : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory} (g : M ⟶ N) :
    ((frobeniusModuleToAffine σ).map g).hom.hom.hom = (tilde.functor R).map g.hom.hom.f := (rfl)

@[simp]
lemma frobeniusModuleToAffine_obj_globalIso
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((frobeniusModuleToAffine σ).obj M).globalIso =
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec R))
        ((tilde.functor R).mapIso M.obj.linearization.symm ≪≫
          (tildeFunctorCompPullbackIso σ).symm.app M.obj.carrier ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ)
            ((frobeniusModuleToAffine σ).obj M).sheaf).symm) := by
  exact globalIso_ofGlobalIso _ _

/-- The counit with the source of the composite functor for dependent rewriting. -/
private def affineEquivalenceUnitSymmSheafIso
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).sheaf ≅ E.sheaf :=
  (finiteProjectiveEquiv R).counitIso.app E.sheaf

private lemma affineEquivalenceUnitSymmSheafIso_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (affineEquivalenceUnitSymmSheafIso σ E).hom.hom =
      (tilde.adjunction (R := R)).counit.app E.sheaf.obj := by
  exact finiteProjectiveEquiv_counitIso_hom_app_hom E.sheaf

private lemma affineEquivalenceUnitSymmSheafIso_inv_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (affineEquivalenceUnitSymmSheafIso σ E).inv.hom =
      ((finiteProjectiveEquiv R).counitIso.inv.app E.sheaf).hom := (rfl)

/-- Compatibility of the counit of `tilde.adjunction` with global connection isomorphisms. -/
private lemma affineEquivalence_unitIso_comm
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ).obj E).globalIso.hom ≫
        (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map
          (affineEquivalenceUnitSymmSheafIso σ E).hom =
      (affineEquivalenceUnitSymmSheafIso σ E).hom ≫ E.globalIso.hom := by
  have hm := mateEquiv_counit (tilde.adjunction (R := R)) (tilde.adjunction (R := R))
    (tildeFunctorCompPullbackIso σ).inv E.sheaf.obj
  rw [← CommRingCat.Hom.moduleSpecΓPullback_eq_mate,
    ← CommRingCat.Hom.moduleSpecΓPullbackIso_hom] at hm
  apply ObjectProperty.hom_ext
  dsimp only [Functor.comp_obj, affineToFrobeniusModule, frobeniusModuleToAffine]
  rw [globalIso_ofGlobalIso]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    eqToIso.hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    affineEquivalenceUnitSymmSheafIso_hom_hom,
    Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, eqToIso.inv, ObjectProperty.ι_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← reassoc_of% hm, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, (tilde.adjunction (R := R)).counit_naturality_assoc]
  simp

/-- Compatibility of `tilde.toTildeΓNatIso` with Frobenius module linearizations. -/
private lemma affineEquivalence_counitIso_comm
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    (ModuleCat.extendScalars σ.hom).map ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom ≫
        ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj M).obj.linearization.hom =
      M.obj.linearization.hom ≫ ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom := by
  dsimp only [Functor.id_obj, Functor.comp_obj, affineToFrobeniusModule, frobeniusModuleToAffine]
  simp only [Iso.app_hom, Iso.trans_hom, CommRingCat.Hom.moduleSpecΓPullbackIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]
  rw [globalIso_ofGlobalIso,
    reassoc_of% (CommRingCat.Hom.extendScalars_toTildeΓ_comp_moduleSpecΓPullback σ M.obj.carrier)]
  simp only [ObjectProperty.homMk_hom, ObjectProperty.isoMk_inv, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, eqToIso.inv, eqToIso.hom, Category.assoc]
  rw [← moduleSpecΓFunctor.map_comp]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc]
  exact ((tilde.toTildeΓNatIso (R := R)).hom.naturality M.obj.linearization.hom).symm

/-- The unit on pole-free connections, induced by the counit of the tilde adjunction. -/
def affineUnitIso :
    𝟭 _ ≅ affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ :=
  NatIso.ofComponents
    (fun E ↦ (isoMkOfGlobalIso (affineEquivalenceUnitSymmSheafIso σ E)
      (affineEquivalence_unitIso_comm σ E)).symm)
    fun {E F} f ↦ hom_ext <| ObjectProperty.hom_ext _ <| by
      have hn := (finiteProjectiveEquiv R).counitIso.inv.naturality f.hom.hom
      have hmap : ((frobeniusModuleToAffine σ).map
          ((affineToFrobeniusModule σ).map f)).hom.hom.hom =
          (tilde.functor R).map (moduleSpecΓFunctor.map f.hom.hom.hom) :=
        congrArg (tilde.functor R).map (FrobeniusModuleCat.homMk_hom_f _ _)
      simp only [Functor.comp_map, Functor.id_map, Iso.symm_hom,
        ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
      rw [isoMk_inv_hom_hom, isoMk_inv_hom_hom, hmap]
      exact congrArg (fun k ↦ k.hom) hn

/-- The counit on finite projective modules, induced by the global sections of a tilde sheaf. -/
def affineCounitIso :
    frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ (ObjectProperty.isoMk _ <| FrobeniusModuleCat.isoMk
      (M := M.obj)
      (N := ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj M).obj)
      ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier)
      (affineEquivalence_counitIso_comm σ M)).symm)
    fun {M N} φ ↦ ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
      simp only [Functor.comp_map, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
        FrobeniusModuleCat.comp_hom_f, Iso.symm_hom, affineToFrobeniusModule,
        frobeniusModuleToAffine, ObjectProperty.homMk_hom, FrobeniusModuleCat.homMk_hom_f,
        ObjectProperty.isoMk_inv]
      have hinv (K : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) (he) :
          (FrobeniusModuleCat.isoMk
            (M := K.obj)
            (N := ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj K).obj)
            ((tilde.toTildeΓNatIso (R := R)).app K.obj.carrier) he).inv.hom.f =
            (tilde.toTildeΓNatIso (R := R)).inv.app K.obj.carrier :=
        (FrobeniusModuleCat.isoMk_inv_hom_f _ he).trans (Iso.app_inv _ _)
      exact (congrArg (fun k ↦ _ ≫ k) (hinv N _)).trans
        (((tilde.toTildeΓNatIso (R := R)).inv.naturality φ.hom.hom.f).trans
          (congrArg (fun k ↦ k ≫ _) (hinv M _).symm))

/-- **Affine equivalence for pole-free relative difference connections.** Over `Spec R` with an
endomorphism `σ : R ⟶ R`, pole-free relative difference connections are equivalent to finite
projective linearized Frobenius modules over `(R, σ)`. -/
-- The types of the four unit and counit projection lemmas reduce through both functors.
@[expose]
def affineEquivalence :
    RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) ≌
      (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory where
  functor := affineToFrobeniusModule σ
  inverse := frobeniusModuleToAffine σ
  unitIso := affineUnitIso σ
  counitIso := affineCounitIso σ
  functor_unitIso_comp E := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
    simp only [affineUnitIso, affineCounitIso, affineToFrobeniusModule, frobeniusModuleToAffine,
      NatIso.ofComponents_hom_app,
      ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
      ObjectProperty.homMk_hom, FrobeniusModuleCat.homMk_hom_f, Iso.symm_hom,
      ObjectProperty.FullSubcategory.id_hom, FrobeniusModuleCat.id_hom_f]
    refine (congrArg (fun k ↦ _ ≫ k) (FrobeniusModuleCat.isoMk_inv_hom_f _ _)).trans ?_
    erw [isoMk_inv_hom_hom]
    exact congrArg (fun k ↦ k.hom)
      ((finiteProjectiveEquiv R).symm.functor_unitIso_comp E.sheaf)

@[simp]
lemma affineEquivalence_functor :
    (affineEquivalence σ).functor = affineToFrobeniusModule σ := (rfl)

@[simp]
lemma affineEquivalence_inverse :
    (affineEquivalence σ).inverse = frobeniusModuleToAffine σ := (rfl)

@[simp]
lemma affineEquivalence_unitIso_inv_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalence σ).unitIso.inv.app E).hom.hom.hom =
        (tilde.adjunction (R := R)).counit.app E.sheaf.obj := by
  simp only [affineEquivalence, affineUnitIso, NatIso.ofComponents_inv_app, Iso.symm_inv,
    isoMk_hom_hom_hom]
  exact affineEquivalenceUnitSymmSheafIso_hom_hom σ E

@[simp]
lemma affineEquivalence_unitIso_hom_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalence σ).unitIso.hom.app E).hom.hom.hom =
      ((finiteProjectiveEquiv R).counitIso.inv.app E.sheaf).hom := by
  simp only [affineEquivalence, affineUnitIso, NatIso.ofComponents_hom_app, Iso.symm_hom,
    isoMk_inv_hom_hom]
  exact affineEquivalenceUnitSymmSheafIso_inv_hom σ E

@[simp]
lemma affineEquivalence_counitIso_hom_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineEquivalence σ).counitIso.hom.app M).hom.hom.f =
        (tilde.toTildeΓNatIso (R := R)).inv.app M.obj.carrier := by
  simp only [affineEquivalence, affineCounitIso, ObjectProperty.isoMk]
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

@[simp]
lemma affineEquivalence_counitIso_inv_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineEquivalence σ).counitIso.inv.app M).hom.hom.f =
      (tilde.toTildeΓNatIso (R := R)).hom.app M.obj.carrier := by
  simp only [affineEquivalence, affineCounitIso, ObjectProperty.isoMk]
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

end Affine

section BaseChange

variable {R S : CommRingCat.{u}} (f : R ⟶ S) (σ : R ⟶ R) (τ : S ⟶ S) (h : σ ≫ f = f ≫ τ)

include h in
private lemma spec_map_comm : Spec.map f ≫ Spec.map σ = Spec.map τ ≫ Spec.map f := by
  rw [← Spec.map_comp, ← Spec.map_comp, h]

/-- Compatibility of the inverse global connection isomorphism with `pullbackTop`. -/
private lemma pullbackTop_globalIso_inv_comm
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (Scheme.Modules.pullbackCompIsoOfCommSq
      (CommSq.mk (spec_map_comm f σ τ h))).inv.app E.sheaf.obj ≫
        (Scheme.Modules.pullback (Spec.map f)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
            E.globalIso.inv.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm =
      (Scheme.Modules.pullback (Spec.map τ)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map τ)
          ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf)).symm ≫
        ((pullbackTop (Spec.map f) (spec_map_comm f σ τ h)).obj
          E).globalIso.inv.hom := by
  rw [pullbackTop_obj_globalIso]
  dsimp only [pullbackTop, Functor.comp_obj, enlarge, pullback]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    pullbackCompIsoOfCommSq_inv_app_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Section-level naturality for pulling back a global section along `Spec σ` and `Spec f` and
applying a morphism `u : σ^* E ⟶ E`. -/
private lemma pullbackSections_commSq_step
    (E : FiniteLocallyFreeSheaf (Spec R)) (m : Γ(E.obj, ⊤))
    (u : (Scheme.Modules.pullback (Spec.map σ)).obj E.obj ⟶ E.obj) :
    let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E
    let hsq : CommSq (Spec.map f) (Spec.map τ) (Spec.map σ) (Spec.map f) :=
      CommSq.mk (spec_map_comm f σ τ h)
    let s₀ := (Spec.map τ).pullbackSections
      ((Scheme.Modules.pullback (Spec.map f)).obj E.obj) ⊤
      ((Spec.map f).pullbackSections E.obj ⊤ m)
    (moduleSpecΓFunctor.map (eqToHom p.symm))
        ((Spec.map f).pullbackSections E.obj ⊤
          (moduleSpecΓFunctor.map u ((Spec.map σ).pullbackSections E.obj ⊤ m))) =
      ((Scheme.Modules.pullbackCompIsoOfCommSq hsq).inv.app E.obj ≫
        (Scheme.Modules.pullback (Spec.map f)).map u ≫ eqToHom p.symm).app ⊤ s₀ := by
  intro p hsq s₀
  have hnat := (Spec.map f).pullbackSections_naturality
    ((Scheme.Modules.pullback (Spec.map σ)).obj E.obj) ⊤ u
    ((Spec.map σ).pullbackSections E.obj ⊤ m)
  have hpb := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections hsq.flip E.obj m
  rw [← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip hsq E.obj] at hpb
  have h1 := congrArg (fun x ↦
    ((Scheme.Modules.pullback (Spec.map f)).map u ≫ eqToHom p.symm).app ⊤ x) hpb
  refine (congrArg (fun x ↦ (moduleSpecΓFunctor.map (eqToHom p.symm))
    ((Spec.map f).pullbackSections E.obj ⊤ x))
    (AlgebraicGeometry.moduleSpecΓFunctor_map_apply u _)).trans ?_
  refine (congrArg (moduleSpecΓFunctor.map (eqToHom p.symm)) hnat.symm).trans <|
    (AlgebraicGeometry.moduleSpecΓFunctor_map_apply (eqToHom p.symm) _).trans ?_
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1 ⊢
  exact h1.symm

/-- Compatibility of the global-sections base-change isomorphism with the Frobenius operators on
`affineToFrobeniusModule`. -/
private lemma affineToFrobeniusModulePullbackIso_frobenius
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData))
    (m : moduleSpecΓFunctor.obj E.sheaf.obj) :
    (f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
      moduleSpecΓFunctor.mapIso (eqToIso
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm)).hom
      ((1 : S) ⊗ₜ[R, f.hom] ((affineToFrobeniusModule σ).obj E).obj.frobenius m) =
    ((affineToFrobeniusModule τ).obj
      ((pullbackTop (Spec.map f) (spec_map_comm f σ τ h)).obj
        E)).obj.frobenius
      ((f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm)).hom
        ((1 : S) ⊗ₜ[R, f.hom] m)) := by
  let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf
  let e : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⟶
      moduleSpecΓFunctor.obj ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf).obj :=
    (moduleSpecΓFunctor.map (eqToHom p.symm))
  let u := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
    E.globalIso.inv.hom
  let y : moduleSpecΓFunctor.obj E.sheaf.obj := ((affineToFrobeniusModule σ).obj E).obj.frobenius m
  let m' : Γ(E.sheaf.obj, ⊤) := m
  let E' := (pullbackTop (Spec.map f) (spec_map_comm f σ τ h)).obj E
  let v := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map τ) E'.sheaf).symm ≫
    E'.globalIso.inv.hom
  let s₀ := (Spec.map τ).pullbackSections
    ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⊤
    ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m')
  have heq := (Spec.map τ).pullbackSections_naturality
    ((Scheme.Modules.pullback (Spec.map f)).obj E.sheaf.obj) ⊤ (eqToHom p.symm)
    ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m')
  have he_app : (eqToHom p.symm).app ⊤ ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m') =
      e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m') :=
    (AlgebraicGeometry.moduleSpecΓFunctor_map_apply (eqToHom p.symm) _).symm
  have hstep3 :
      ((Scheme.Modules.pullback (Spec.map τ)).map (eqToHom p.symm) ≫ v).app ⊤ s₀ =
        moduleSpecΓFunctor.map v
          ((Spec.map τ).pullbackSections E'.sheaf.obj ⊤
            (e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m'))) :=
    (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app _ _) s₀).trans <|
      (ConcreteCategory.comp_apply _ _ s₀).trans <|
      (congrArg (v.app ⊤) (heq.trans (congrArg ((Spec.map τ).pullbackSections E'.sheaf.obj ⊤)
        he_app))).trans
      (AlgebraicGeometry.moduleSpecΓFunctor_map_apply v _).symm
  have htmul (z : moduleSpecΓFunctor.obj E.sheaf.obj) :
      (f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso p.symm)).hom ((1 : S) ⊗ₜ[R, f.hom] z) =
      e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ z) :=
    (ModuleCat.comp_apply (f.moduleSpecΓPullbackIso E.sheaf.obj).hom e
      ((1 : S) ⊗ₜ[R, f.hom] z)).trans
      (congrArg e (CommRingCat.Hom.moduleSpecΓPullbackIso_hom_one_tmul f E.sheaf.obj z))
  refine (htmul y).trans <|
    (congrArg (fun x ↦ e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ x))
      (affineToFrobeniusModule_obj_frobenius σ E m)).trans <|
    (pullbackSections_commSq_step f σ τ h E.sheaf m' u).trans <|
    (congrArg (fun k ↦ k.app ⊤ s₀) (pullbackTop_globalIso_inv_comm f σ τ h E)).trans <|
    hstep3.trans <|
    (affineToFrobeniusModule_obj_frobenius τ E'
      (e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m'))).symm.trans
      (congrArg ((affineToFrobeniusModule τ).obj E').obj.frobenius (htmul m).symm)

/-- Base-change compatibility of `affineEquivalence` along an intertwining ring homomorphism
`f : R ⟶ S` with `σ ≫ f = f ≫ τ`. -/
def affineEquivalencePullbackIso :
    affineToFrobeniusModule σ ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective f.hom (by
          ext r
          exact congrArg (fun k : R ⟶ S ↦ k.hom r) h) ≅
      pullbackTop (Spec.map f) (by rw [← Spec.map_comp, ← Spec.map_comp, h]) ⋙
        affineToFrobeniusModule τ :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ <| FrobeniusModuleCat.isoMkOfFrobenius
      ((moduleSpecΓPullbackFiniteLocallyFreeIso f).app E.sheaf)
      (FrobeniusModuleCat.map_extendScalars_frobenius f.hom _ _ fun m ↦ by
        erw [moduleSpecΓPullbackFiniteLocallyFreeIso_app]
        exact affineToFrobeniusModulePullbackIso_frobenius f σ τ h E m))
    fun {X Y} g ↦ ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
      have hnat := (moduleSpecΓPullbackFiniteLocallyFreeIso f).hom.naturality g.hom.hom
      simp only [Functor.comp_map, ObjectProperty.ι_map] at hnat
      simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
        FrobeniusModuleCat.comp_hom_f, FrobeniusModuleCat.extendScalarsFiniteProjective_map_hom,
        FrobeniusModuleCat.extendScalars_map_hom_f, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom, affineToFrobeniusModule_map_hom_hom_f, pullbackTop_map_hom]
      erw [FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f,
        FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f]
      exact hnat

@[simp]
lemma affineEquivalencePullbackIso_hom_app_hom_hom_f
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalencePullbackIso f σ τ h).hom.app E).hom.hom.f =
      (f.moduleSpecΓPullbackIso E.sheaf.obj).hom ≫
        moduleSpecΓFunctor.map (eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm) := by
  simp only [affineEquivalencePullbackIso, NatIso.ofComponents_hom_app,
    ObjectProperty.isoMk, ObjectProperty.homMk_hom]
  erw [FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f]
  rw [moduleSpecΓPullbackFiniteLocallyFreeIso_app]
  exact Iso.trans_hom _ _

@[simp]
lemma affineEquivalencePullbackIso_inv_app_hom_hom_f
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalencePullbackIso f σ τ h).inv.app E).hom.hom.f =
      moduleSpecΓFunctor.map (eqToHom
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf)) ≫
        (f.moduleSpecΓPullbackIso E.sheaf.obj).inv := by
  simp only [affineEquivalencePullbackIso, NatIso.ofComponents_inv_app,
    ObjectProperty.isoMk, ObjectProperty.homMk_hom]
  erw [FrobeniusModuleCat.isoMkOfFrobenius_inv_hom_f]
  rw [moduleSpecΓPullbackFiniteLocallyFreeIso_app]
  exact Iso.trans_inv _ _

end BaseChange

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
