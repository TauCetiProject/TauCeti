/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.AlgebraicGeometry.DifferenceConnection.PoleFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pullback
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
`f : R ⟶ S` (`affineToFrobeniusModulePullbackIso`).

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
      have hgi : ((FiniteLocallyFreeSheaf.pullback (Spec.map σ)).map f.hom.hom).hom ≫
          F.globalIso.inv.hom = E.globalIso.inv.hom ≫ f.hom.hom.hom := by
        simpa only [ObjectProperty.FullSubcategory.comp_hom] using congrArg
          (fun k : (FiniteLocallyFreeSheaf.pullback (Spec.map σ)).obj E.sheaf ⟶ F.sheaf ↦ k.hom)
          (CommSq.mk (comm_globalIso f)).horiz_inv.w.symm
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map,
        eqToIso.hom, Functor.map_comp, Category.assoc]
      rw [reassoc_of% hnat]
      simpa only [Category.assoc, Functor.map_comp]
        using congrArg (fun k ↦ (σ.moduleSpecΓPullbackIso E.sheaf.obj).hom ≫
          moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫ k))
          hgi
  map_id _ := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans (moduleSpecΓFunctor.map_id _)
  map_comp f g := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <|
    (FrobeniusModuleCat.homMk_hom_f _ _).trans <|
      (moduleSpecΓFunctor.map_comp f.hom.hom.hom g.hom.hom.hom).trans (by
        simp only [ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
          ObjectProperty.homMk_hom, FrobeniusModuleCat.homMk_hom_f])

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
@[simp↓] theorem affineToFrobeniusModule_obj_frobenius_apply
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData))
    (m : moduleSpecΓFunctor.obj E.sheaf.obj) :
    (FrobeniusModuleCat.frobenius ((affineToFrobeniusModule σ).obj E).obj) m =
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
    let E := (FrobeniusModuleCat.forgetFiniteProjective σ.hom ⋙
      (finiteProjectiveEquiv R).functor).obj M
    ofGlobalIso E <|
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree (Spec R))
        ((tilde.functor R).mapIso M.obj.linearization.symm ≪≫
          (tildeFunctorCompPullbackIso σ).symm.app M.obj.carrier ≪≫
          eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E).symm)
  map {M N} φ :=
    homMkOfGlobalIso ((FrobeniusModuleCat.forgetFiniteProjective σ.hom ⋙
      (finiteProjectiveEquiv R).functor).map φ) <| by
      apply ObjectProperty.hom_ext
      have hlin :
          M.obj.linearization.inv ≫ (ModuleCat.extendScalars σ.hom).map φ.hom.hom.f =
            φ.hom.hom.f ≫ N.obj.linearization.inv := by
        exact (CommSq.mk
          (FrobeniusModuleCat.map_hom_f_comp_linearization_hom φ.hom)).vert_inv.w.symm
      have hnat := (tildeFunctorCompPullbackIso σ).inv.naturality φ.hom.hom.f
      dsimp only [Functor.comp_map] at hnat
      rw [globalIso_ofGlobalIso, globalIso_ofGlobalIso]
      have h := congrArg (fun f ↦ (tilde.functor R).map M.obj.linearization.inv ≫ f) hnat.symm
      simp only [← Category.assoc, ← Functor.map_comp, hlin] at h
      simp only [Functor.map_comp, Category.assoc] at h
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
      -- Normalize the two presentations of the tilde module before cancelling transports.
      let E := (FrobeniusModuleCat.forgetFiniteProjective σ.hom ⋙
        (finiteProjectiveEquiv R).functor).obj
      let p (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
          (Scheme.Modules.pullback (Spec.map σ)).obj ((tilde.functor R).obj M.obj.carrier) =
          ((FiniteLocallyFreeSheaf.pullback (Spec.map σ)).obj (E M)).obj :=
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) (E M)).symm
      change (((tilde.functor R).mapIso M.obj.linearization.symm ≪≫
        (tildeFunctorCompPullbackIso σ).symm.app M.obj.carrier ≪≫ eqToIso (p M)).hom ≫
        (eqToHom (p M).symm ≫ (Scheme.Modules.pullback (Spec.map σ)).map
          ((tilde.functor R).map φ.hom.hom.f) ≫ eqToHom (p N))) =
        (tilde.functor R).map φ.hom.hom.f ≫ ((tilde.functor R).mapIso N.obj.linearization.symm ≪≫
          (tildeFunctorCompPullbackIso σ).symm.app N.obj.carrier ≪≫ eqToIso (p N)).hom
      generalize_proofs
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso.hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      simpa only [Category.assoc] using congrArg (· ≫ eqToHom (p N)) h
  map_id M := hom_ext <| ObjectProperty.hom_ext _ <| (tilde.functor R).map_id M.obj.carrier
  map_comp f g := hom_ext <| ObjectProperty.hom_ext _ <|
    (tilde.functor R).map_comp f.hom.hom.f g.hom.hom.f

@[simp]
lemma affineToFrobeniusModule_obj_carrier
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModule σ).obj E).obj.carrier = moduleSpecΓFunctor.obj E.sheaf.obj := rfl

@[simp]
lemma affineToFrobeniusModule_map_hom_hom_f
    {E F : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)} (g : E ⟶ F) :
    ((affineToFrobeniusModule σ).map g).hom.hom.f = moduleSpecΓFunctor.map g.hom.hom.hom :=
  FrobeniusModuleCat.homMk_hom_f _ _

@[simp]
lemma frobeniusModuleToAffine_obj_sheaf_obj
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((frobeniusModuleToAffine σ).obj M).sheaf.obj = (tilde.functor R).obj M.obj.carrier := rfl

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
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom]
  dsimp only [Functor.comp_obj]
  rw [frobeniusModuleToAffine_obj_globalIso, affineToFrobeniusModule_obj_linearization]
  let e := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf
  let c := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ)
    (⟨(tilde.functor R).obj (moduleSpecΓFunctor.obj E.sheaf.obj),
      ((finiteProjectiveEquiv R).functor.obj
        ((finiteProjectiveEquiv R).inverse.obj E.sheaf)).property⟩)
  -- The reconstructed sheaf is definitionally the tilde of its global sections. The transports
  -- from the global isomorphism and the map of the counit use this same sheaf, with the
  -- counit source written as c so the transports can cancel.
  change (tilde.functor R).map (moduleSpecΓFunctor.map
      (E.globalIso.hom.hom ≫ eqToHom e) ≫ (σ.moduleSpecΓPullbackIso E.sheaf.obj).inv) ≫
      ((tildeFunctorCompPullbackIso σ).inv.app (moduleSpecΓFunctor.obj E.sheaf.obj) ≫
        eqToHom c.symm) ≫ eqToHom c ≫
        (Scheme.Modules.pullback (Spec.map σ)).map E.sheaf.obj.fromTildeΓ ≫ eqToHom e.symm =
      E.sheaf.obj.fromTildeΓ ≫ E.globalIso.hom.hom
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← tilde_adjunction_counit_app]
  rw [← reassoc_of% hm, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, (tilde.adjunction (R := R)).counit_naturality_assoc]
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congrArg (· ≫ E.globalIso.hom.hom) (tilde_adjunction_counit_app E.sheaf.obj)

/-- Compatibility of `tilde.toTildeΓNatIso` with Frobenius module linearizations. -/
private lemma affineEquivalence_counitIso_comm
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    (ModuleCat.extendScalars σ.hom).map ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom ≫
        ((frobeniusModuleToAffine σ ⋙ affineToFrobeniusModule σ).obj M).obj.linearization.hom =
      M.obj.linearization.hom ≫ ((tilde.toTildeΓNatIso (R := R)).app M.obj.carrier).hom := by
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [affineToFrobeniusModule_obj_linearization]
  rw [frobeniusModuleToAffine_obj_globalIso]
  let e := (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ)
    ⟨(tilde.functor R).obj M.obj.carrier,
      ((frobeniusModuleToAffine σ).obj M).sheaf.property⟩).symm
  -- The source of the pullback transport is definitionally the pullback of the
  -- reconstructed tilde sheaf. Writing both endpoints with that sheaf lets e cancel.
  change (ModuleCat.extendScalars σ.hom).map (tilde.toTildeΓNatIso.hom.app M.obj.carrier) ≫
      (σ.moduleSpecΓPullbackIso ((tilde.functor R).obj M.obj.carrier)).hom ≫
        moduleSpecΓFunctor.map (eqToHom e ≫ (eqToHom e.symm ≫
          (tildeFunctorCompPullbackIso σ).hom.app M.obj.carrier) ≫
          (tilde.functor R).map M.obj.linearization.hom) = _
  rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Iso.app_hom]
  rw [reassoc_of% (CommRingCat.Hom.extendScalars_toTildeΓNatIso_comp_moduleSpecΓPullback
      σ M.obj.carrier), ← moduleSpecΓFunctor.map_comp, Iso.inv_hom_id_app_assoc]
  · exact ((tilde.toTildeΓNatIso (R := R)).hom.naturality M.obj.linearization.hom).symm

/-- The unit on pole-free connections, induced by the counit of the tilde adjunction. -/
def affineUnitIso :
    𝟭 _ ≅ affineToFrobeniusModule σ ⋙ frobeniusModuleToAffine σ :=
  NatIso.ofComponents
    (fun E ↦ (isoMkOfGlobalIso (affineEquivalenceUnitSymmSheafIso σ E)
      (affineEquivalence_unitIso_comm σ E)).symm)
    fun {E F} f ↦ hom_ext <| ObjectProperty.hom_ext _ <| by
      have hn := (finiteProjectiveEquiv R).counitIso.inv.naturality f.hom.hom
      simp only [Functor.comp_map, Functor.id_map, Iso.symm_hom,
        ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
      rw [isoMk_inv_hom_hom, isoMk_inv_hom_hom, frobeniusModuleToAffine_map_hom_hom_hom,
        affineToFrobeniusModule_map_hom_hom_f]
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
        FrobeniusModuleCat.comp_hom_f, Iso.symm_hom, affineToFrobeniusModule_map_hom_hom_f,
        frobeniusModuleToAffine_map_hom_hom_hom, ObjectProperty.isoMk_inv]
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

@[simp]
lemma affineUnitIso_inv_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineUnitIso σ).inv.app E).hom.hom.hom =
      E.sheaf.obj.fromTildeΓ := by
  simp only [affineUnitIso, NatIso.ofComponents_inv_app, Iso.symm_inv, isoMk_hom_hom_hom]
  exact finiteProjectiveEquiv_counitIso_hom_app_hom E.sheaf

@[simp]
lemma affineUnitIso_hom_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineUnitIso σ).hom.app E).hom.hom.hom =
      @inv _ _ _ _ E.sheaf.obj.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.sheaf.obj) := by
  simp only [affineUnitIso, NatIso.ofComponents_hom_app, Iso.symm_hom]
  have hproj := isoMk_inv_hom_hom (affineEquivalenceUnitSymmSheafIso σ E)
    ((comm_globalIso_iff _).mp (affineEquivalence_unitIso_comm σ E))
  exact (congrArg (fun k ↦ k.hom) hproj).trans
    ((congrArg (fun k ↦ k.hom) (Iso.app_inv (finiteProjectiveEquiv R).counitIso E.sheaf)).trans
      (finiteProjectiveEquiv_counitIso_inv_app_hom E.sheaf))

@[simp]
lemma affineCounitIso_hom_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineCounitIso σ).hom.app M).hom.hom.f =
        (tilde.toTildeΓNatIso (R := R)).inv.app M.obj.carrier := by
  simp only [affineCounitIso, NatIso.ofComponents_hom_app, Iso.symm_hom, ObjectProperty.isoMk_inv]
  exact FrobeniusModuleCat.isoMk_inv_hom_f _ _

@[simp]
lemma affineCounitIso_inv_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineCounitIso σ).inv.app M).hom.hom.f =
      (tilde.toTildeΓNatIso (R := R)).hom.app M.obj.carrier := by
  simp only [affineCounitIso, NatIso.ofComponents_inv_app, Iso.symm_inv, ObjectProperty.isoMk_hom]
  exact FrobeniusModuleCat.isoMk_hom_hom_f _ _

-- The dependent endpoints of the unit and counit component equations require this reduction.
/-- **Affine equivalence for pole-free relative difference connections.** Over `Spec R` with an
endomorphism `σ : R ⟶ R`, pole-free relative difference connections are equivalent to finite
projective linearized Frobenius modules over `(R, σ)`. -/
@[expose]
def affineEquivalence :
    RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData) ≌
      (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory where
  functor := affineToFrobeniusModule σ
  inverse := frobeniusModuleToAffine σ
  unitIso := affineUnitIso σ
  counitIso := affineCounitIso σ
  functor_unitIso_comp E := ObjectProperty.hom_ext _ <| FrobeniusModuleCat.hom_ext <| by
    simp only [ObjectProperty.FullSubcategory.comp_hom, FrobeniusModuleCat.comp_hom_f,
      ObjectProperty.FullSubcategory.id_hom, FrobeniusModuleCat.id_hom_f,
      affineToFrobeniusModule_map_hom_hom_f, affineUnitIso_hom_app_hom_hom_hom,
      affineCounitIso_hom_app_hom_hom_f]
    have htriangle := congrArg (fun k ↦ k.hom)
      ((finiteProjectiveEquiv R).inverse_counitInv_comp E.sheaf)
    simp only [ObjectProperty.FullSubcategory.comp_hom, finiteProjectiveEquiv_inverse_map_hom,
      finiteProjectiveEquiv_counitIso_inv_app_hom, finiteProjectiveEquiv_unitIso_inv_app_hom]
      at htriangle
    exact htriangle

@[simp]
lemma affineEquivalence_functor :
    (affineEquivalence σ).functor = affineToFrobeniusModule σ := (rfl)

@[simp]
lemma affineEquivalence_inverse :
    (affineEquivalence σ).inverse = frobeniusModuleToAffine σ := (rfl)

/-- The inverse unit component is the tilde adjunction counit on the underlying sheaf. -/
@[simp]
lemma affineEquivalence_unitIso_inv_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalence σ).unitIso.inv.app E).hom.hom.hom = E.sheaf.obj.fromTildeΓ :=
  affineUnitIso_inv_app_hom_hom_hom σ E

/-- The unit component is inverse to the tilde adjunction counit on the underlying sheaf. -/
@[simp]
lemma affineEquivalence_unitIso_hom_app_hom_hom_hom
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineEquivalence σ).unitIso.hom.app E).hom.hom.hom =
      @inv _ _ _ _ E.sheaf.obj.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent E.sheaf.obj) :=
  affineUnitIso_hom_app_hom_hom_hom σ E

/-- The counit component identifies the global sections of the tilde sheaf with its module. -/
@[simp]
lemma affineEquivalence_counitIso_hom_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineEquivalence σ).counitIso.hom.app M).hom.hom.f =
      (tilde.toTildeΓNatIso (R := R)).inv.app M.obj.carrier :=
  affineCounitIso_hom_app_hom_hom_f σ M

/-- The inverse counit component sends a module to the global sections of its tilde sheaf. -/
@[simp]
lemma affineEquivalence_counitIso_inv_app_hom_hom_f
    (M : (FrobeniusModuleCat.isFiniteProjective σ.hom).FullSubcategory) :
    ((affineEquivalence σ).counitIso.inv.app M).hom.hom.f =
      (tilde.toTildeΓNatIso (R := R)).hom.app M.obj.carrier :=
  affineCounitIso_inv_app_hom_hom_f σ M

end Affine

section BaseChange

variable {R S : CommRingCat.{u}} (f : R ⟶ S) (σ : R ⟶ R) (τ : S ⟶ S) (h : σ ≫ f = f ≫ τ)

/-- Compatibility of the inverse global connection isomorphism with `pullbackTop`. -/
private lemma pullbackTop_globalIso_inv_comm
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    (Scheme.Modules.pullbackCompIsoOfCommSq
      (Scheme.Spec.map_commSq (CommSq.mk h).op.flip)).inv.app E.sheaf.obj ≫
        (Scheme.Modules.pullback (Spec.map f)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
            E.globalIso.inv.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm =
      (Scheme.Modules.pullback (Spec.map τ)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map τ)
          ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf)).symm ≫
        ((pullbackTop (Spec.map f) ((Scheme.Spec.map_commSq (CommSq.mk h).op.flip).w)).obj
          E).globalIso.inv.hom := by
  have htransport : (Scheme.Modules.pullback (Spec.map τ)).map
      (eqToHom (pullback_obj_obj (Spec.map f) E.sheaf).symm) ≫
      eqToHom (pullback_obj_obj (Spec.map τ)
        ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf)).symm ≫
      eqToHom ((pullback_obj_obj (Spec.map τ)
        ((FiniteLocallyFreeSheaf.pullback (Spec.map f)).obj E.sheaf)).trans
        (congrArg (Scheme.Modules.pullback (Spec.map τ)).obj
          (pullback_obj_obj (Spec.map f) E.sheaf))) = 𝟙 _ := by
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]
    exact eqToHom_refl _ _
  rw [pullbackTop_obj_globalIso_inv_hom]
  exact (Category.id_comp _).symm.trans ((reassoc_of% htransport) _).symm

/-- Section-level naturality for pulling back a global section along `Spec σ` and `Spec f` and
applying a morphism `u : σ^* E ⟶ E`. -/
private lemma pullbackSections_commSq_step
    (E : FiniteLocallyFreeSheaf (Spec R)) (m : Γ(E.obj, ⊤))
    (u : (Scheme.Modules.pullback (Spec.map σ)).obj E.obj ⟶ E.obj) :
    let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E
    let hsq : CommSq (Spec.map f) (Spec.map τ) (Spec.map σ) (Spec.map f) :=
      Scheme.Spec.map_commSq (CommSq.mk h).op.flip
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
      ((pullbackTop (Spec.map f) ((Scheme.Spec.map_commSq (CommSq.mk h).op.flip).w)).obj
        E)).obj.frobenius
      ((f.moduleSpecΓPullbackIso E.sheaf.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm)).hom
        ((1 : S) ⊗ₜ[R, f.hom] m)) := by
  let p := FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf
  let e := moduleSpecΓFunctor.map (eqToHom p.symm)
  let u := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map σ) E.sheaf).symm ≫
    E.globalIso.inv.hom
  let y : moduleSpecΓFunctor.obj E.sheaf.obj := ((affineToFrobeniusModule σ).obj E).obj.frobenius m
  let m' : Γ(E.sheaf.obj, ⊤) := m
  let E' := (pullbackTop (Spec.map f) ((Scheme.Spec.map_commSq (CommSq.mk h).op.flip).w)).obj E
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
  -- Naturality moves the source transport through pullback of sections, then the global-sections
  -- functor applies the target connection map.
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
  -- Convert the source tensor to a pulled-back section, commute the square, then apply the
  -- pulled-back connection and convert the target section back to tensor coordinates.
  refine (htmul y).trans <|
    (congrArg (fun x ↦ e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ x))
      (affineToFrobeniusModule_obj_frobenius_apply σ E m)).trans <|
    (pullbackSections_commSq_step f σ τ h E.sheaf m' u).trans <|
    (congrArg (fun k ↦ k.app ⊤ s₀) (pullbackTop_globalIso_inv_comm f σ τ h E)).trans <|
    hstep3.trans <|
    (affineToFrobeniusModule_obj_frobenius_apply τ E'
      (e ((Spec.map f).pullbackSections E.sheaf.obj ⊤ m'))).symm.trans
      (congrArg ((affineToFrobeniusModule τ).obj E').obj.frobenius (htmul m).symm)

/-- Base-change compatibility of `affineToFrobeniusModule` along an intertwining ring homomorphism
`f : R ⟶ S` with `σ ≫ f = f ≫ τ`. -/
def affineToFrobeniusModulePullbackIso :
    affineToFrobeniusModule σ ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective (σ := σ.hom) (τ := τ.hom) f.hom
          (congrArg CommRingCat.Hom.hom h) ≅
      pullbackTop (Spec.map f) ((Scheme.Spec.map_commSq (CommSq.mk h).op.flip).w) ⋙
        affineToFrobeniusModule τ :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ <| FrobeniusModuleCat.isoMkOfFrobenius
      ((moduleSpecΓPullbackFiniteLocallyFreeIso f).app E.sheaf)
      (FrobeniusModuleCat.map_extendScalars_frobenius f.hom _ _ fun m ↦ by
        rw [moduleSpecΓPullbackFiniteLocallyFreeIso_app]
        exact affineToFrobeniusModulePullbackIso_frobenius f σ τ h E m))
    fun {X Y} g ↦ ObjectProperty.hom_ext _ <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom]
      refine FrobeniusModuleCat.isoMkOfFrobenius_hom_naturality _ _ _ _ _ _ ?_
      have hnat := (moduleSpecΓPullbackFiniteLocallyFreeIso f).hom.naturality g.hom.hom
      simp only [Functor.comp_map, ObjectProperty.ι_map] at hnat
      simp only [Functor.comp_map, FrobeniusModuleCat.extendScalarsFiniteProjective_map_hom,
        FrobeniusModuleCat.extendScalars_map_hom_f, affineToFrobeniusModule_map_hom_hom_f,
        pullbackTop_map_hom, Iso.app_hom]
      exact hnat

@[simp]
lemma affineToFrobeniusModulePullbackIso_hom_app_hom_hom_f
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModulePullbackIso f σ τ h).hom.app E).hom.hom.f =
      (f.moduleSpecΓPullbackIso E.sheaf.obj).hom ≫
        moduleSpecΓFunctor.map (eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf).symm) := by
  simp only [affineToFrobeniusModulePullbackIso, NatIso.ofComponents_hom_app,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  exact (FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _).trans
    (moduleSpecΓPullbackFiniteLocallyFreeIso_hom_app f E.sheaf)

@[simp]
lemma affineToFrobeniusModulePullbackIso_inv_app_hom_hom_f
    (E : RelativeDifferenceConnection (Spec.map σ) (⊤ : (Spec R).IdealSheafData)) :
    ((affineToFrobeniusModulePullbackIso f σ τ h).inv.app E).hom.hom.f =
      moduleSpecΓFunctor.map (eqToHom
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Spec.map f) E.sheaf)) ≫
        (f.moduleSpecΓPullbackIso E.sheaf.obj).inv := by
  simp only [affineToFrobeniusModulePullbackIso, NatIso.ofComponents_inv_app,
    ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  exact (FrobeniusModuleCat.isoMkOfFrobenius_inv_hom_f _ _).trans
    (moduleSpecΓPullbackFiniteLocallyFreeIso_inv_app f E.sheaf)

end BaseChange

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
