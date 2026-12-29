/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.CategoryTheory.Functor.Basic
public import TauCeti.CategoryTheory.Inserter.UniversalProperty

/-!
# Functoriality of iso-inserters

Let `L R : C ⥤ D` and `L' R' : C' ⥤ D'` be pairs of parallel functors. Functors `H : C ⥤ C'` and
`G : D ⥤ D'` with isomorphisms `L ⋙ G ≅ H ⋙ L'` and `R ⋙ G ≅ H ⋙ R'` give a functor from the
objects `X` of `C` with an isomorphism `L X ≅ R X` to the objects `X'` of `C'` with an isomorphism
`L' X' ≅ R' X'`. It is an equivalence when `H` is one and `G` is fully faithful.

We also show that the groupoid of isomorphisms of an iso-inserter is the iso-inserter of the
functors induced on the groupoids of isomorphisms of `C` and `D`.

## Main declarations

* `CategoryTheory.Inserter.IsoInserter.map`: the functor induced by `H` and `G`;
* `CategoryTheory.Inserter.IsoInserter.mapEquivalence`: the equivalence induced by an equivalence
  `C ≌ C'` and a fully faithful functor `G`;
* `CategoryTheory.Inserter.IsoInserter.coreEquivalence`: the core of an iso-inserter is the
  iso-inserter of the cores.
-/

public noncomputable section

namespace CategoryTheory.Inserter.IsoInserter

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L R : C ⥤ D} {L' R' : C' ⥤ D'}

section map

variable (H : C ⥤ C') (G : D ⥤ D') (α : L ⋙ G ≅ H ⋙ L') (β : R ⋙ G ≅ H ⋙ R')

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The functor between iso-inserters induced by functors `H : C ⥤ C'` and `G : D ⥤ D'` with
isomorphisms `L ⋙ G ≅ H ⋙ L'` and `R ⋙ G ≅ H ⋙ R'`. It applies `H` to the underlying objects and
`G` to the structure arrows. -/
@[expose, simps! obj_obj_obj obj_obj_hom map_hom_hom]
def map : IsoInserter L R ⥤ IsoInserter L' R' :=
  lift (forget L R ⋙ H) <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (forget L R) α.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (structureIso L R) G ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (forget L R) β ≪≫
          (Functor.associator _ _ _).symm

/-- On underlying objects and morphisms `map H G α β` is `H`. -/
@[simp]
theorem map_comp_forget : map H G α β ⋙ forget L' R' = forget L R ⋙ H := (rfl)

end map

section mapEquivalence

variable (e : C ≌ C') (G : D ⥤ D') (α : L ⋙ G ≅ e.functor ⋙ L') (β : R ⋙ G ≅ e.functor ⋙ R')

variable [G.Faithful]

section Full

variable [G.Full]

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The inverse functor of `mapEquivalence`: it applies `e.inverse` to the underlying objects, and
its structure arrows are the preimages under `G` of the arrows in `map_mapInverse_obj_obj_hom`. -/
@[expose, simps! obj_obj_obj map_hom_hom]
def mapInverse : IsoInserter L' R' ⥤ IsoInserter L R :=
  lift (forget L' R' ⋙ e.inverse) <| Functor.fullyFaithfulCancelRight G <|
    -- The associators and unitors between the whiskerings are identities by definition.
    Functor.isoWhiskerLeft (forget L' R' ⋙ e.inverse) α ≪≫
      Functor.isoWhiskerLeft (forget L' R') (Functor.isoWhiskerRight e.counitIso L') ≪≫
        structureIso L' R' ≪≫
          Functor.isoWhiskerLeft (forget L' R') (Functor.isoWhiskerRight e.counitIso.symm R') ≪≫
            Functor.isoWhiskerLeft (forget L' R' ⋙ e.inverse) β.symm

/-- The structure arrow of the image of `E` under `mapInverse`, after applying the faithful functor
`G`. -/
theorem map_mapInverse_obj_obj_hom (E : IsoInserter L' R') :
    G.map ((mapInverse e G α β).obj E).obj.hom =
      α.hom.app (e.inverse.obj E.obj.obj) ≫ L'.map (e.counitIso.hom.app E.obj.obj) ≫ E.obj.hom ≫
        R'.map (e.counitIso.inv.app E.obj.obj) ≫ β.inv.app (e.inverse.obj E.obj.obj) :=
  -- By definition of `lift` and `Functor.fullyFaithfulCancelRight` the structure arrow is the
  -- preimage of a component of the composite of whiskerings in `mapInverse`, and this component is
  -- the composite on the right-hand side.
  G.map_preimage _

end Full

/-- If the arrows `u` over `X` and `v` over `e.inverse.obj (e.functor.obj X)` correspond to each
other as in `map_mapInverse_obj_obj_hom`, then the unit of `e` is compatible with them. -/
private theorem unitIso_hom_app_comp {X : C} (u : L.obj X ⟶ R.obj X)
    (v : L.obj (e.inverse.obj (e.functor.obj X)) ⟶ R.obj (e.inverse.obj (e.functor.obj X)))
    (h : G.map v = α.hom.app _ ≫ L'.map (e.counitIso.hom.app _) ≫
      (α.inv.app X ≫ G.map u ≫ β.hom.app X) ≫ R'.map (e.counitIso.inv.app _) ≫ β.inv.app _) :
    L.map (e.unitIso.hom.app X) ≫ v = u ≫ R.map (e.unitIso.hom.app X) := by
  have hα : G.map (L.map (e.unitIso.hom.app X)) ≫ α.hom.app (e.inverse.obj (e.functor.obj X)) =
      α.hom.app X ≫ L'.map (e.functor.map (e.unitIso.hom.app X)) :=
    α.hom.naturality (e.unitIso.hom.app X)
  have hβ : R'.map (e.functor.map (e.unitIso.hom.app X)) ≫
      β.inv.app (e.inverse.obj (e.functor.obj X)) =
        β.inv.app X ≫ G.map (R.map (e.unitIso.hom.app X)) :=
    β.inv.naturality (e.unitIso.hom.app X)
  have hc : L'.map (e.functor.map (e.unitIso.hom.app X)) ≫
      L'.map (e.counitIso.hom.app (e.functor.obj X)) = 𝟙 (L'.obj (e.functor.obj X)) :=
    (L'.map_comp _ _).symm.trans
      ((congrArg L'.map (e.functor_unitIso_comp X)).trans (L'.map_id _))
  have hc' : e.counitIso.inv.app (e.functor.obj X) = e.functor.map (e.unitIso.hom.app X) :=
    e.counitInv_app_functor X
  apply G.map_injective
  rw [G.map_comp, h, G.map_comp, hc', reassoc_of% hα, reassoc_of% hc, hβ]
  simp

omit [G.Faithful] in
/-- If the arrows `u` over `X` and `v` over `e.inverse.obj X` correspond to each other as in
`map_mapInverse_obj_obj_hom`, then the counit of `e` is compatible with them. -/
private theorem counitIso_hom_app_comp {X : C'} (u : L'.obj X ⟶ R'.obj X)
    (v : L.obj (e.inverse.obj X) ⟶ R.obj (e.inverse.obj X))
    (h : G.map v = α.hom.app _ ≫ L'.map (e.counitIso.hom.app _) ≫ u ≫
      R'.map (e.counitIso.inv.app _) ≫ β.inv.app _) :
    L'.map (e.counitIso.hom.app X) ≫ u =
      (α.inv.app _ ≫ G.map v ≫ β.hom.app _) ≫ R'.map (e.counitIso.hom.app X) := by
  have hc : R'.map (e.counitIso.inv.app X) ≫ R'.map (e.counitIso.hom.app X) = 𝟙 (R'.obj X) :=
    (R'.map_comp _ _).symm.trans
      ((congrArg R'.map (e.counitIso.inv_hom_id_app X)).trans (R'.map_id _))
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, hc]
  simp

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- An equivalence `e : C ≌ C'` and a fully faithful functor `G : D ⥤ D'`, with isomorphisms
`L ⋙ G ≅ e.functor ⋙ L'` and `R ⋙ G ≅ e.functor ⋙ R'`, give an equivalence of iso-inserters. -/
@[expose, simps! functor inverse unitIso_hom_app_hom_hom unitIso_inv_app_hom_hom
  counitIso_hom_app_hom_hom counitIso_inv_app_hom_hom]
def mapEquivalence [G.Full] : IsoInserter L R ≌ IsoInserter L' R' where
  functor := map e.functor G α β
  inverse := mapInverse e G α β
  -- The structure arrows are rewritten with the lemmas about them. After that `exact` only
  -- evaluates the composite and identity functors of the unit and the counit at `E`. The proofs are
  -- tactic blocks because the exposed body cannot mention the private lemmas.
  -- The naturality squares and the triangle are those of `e`: by definition the two functors act on
  -- underlying morphisms as `e.functor` and `e.inverse` (`map_map_hom_hom`,
  -- `mapInverse_map_hom_hom`).
  unitIso := NatIso.ofComponents (fun E ↦ isoMk (e.unitIso.app E.obj.obj) (by
      have h := map_mapInverse_obj_obj_hom e G α β ((map e.functor G α β).obj E)
      rw [map_obj_obj_hom] at h
      exact unitIso_hom_app_comp e G α β E.obj.hom _ h))
    fun f ↦ hom_ext (e.unitIso.hom.naturality f.hom.hom)
  counitIso := NatIso.ofComponents (fun E ↦ isoMk (e.counitIso.app E.obj.obj)
      (by
        have h := counitIso_hom_app_comp e G α β E.obj.hom _ (map_mapInverse_obj_obj_hom e G α β E)
        exact h.trans (congrArg (· ≫ _)
          (map_obj_obj_hom e.functor G α β ((mapInverse e G α β).obj E)).symm)))
    fun f ↦ hom_ext (e.counitIso.hom.naturality f.hom.hom)
  functor_unitIso_comp E := hom_ext (e.functor_unitIso_comp E.obj.obj)

end mapEquivalence

section core

variable (L R) in
-- The body is exposed so that the images of objects under the two functors have by definition the
-- underlying objects of the lemmas below, which statements about their structure arrows need.
/-- The groupoid of isomorphisms of an iso-inserter is the iso-inserter of the functors induced on
the groupoids of isomorphisms: an object of either is an object `X` with an isomorphism
`L X ≅ R X`. -/
@[expose]
def coreEquivalence : Core (IsoInserter L R) ≌ IsoInserter L.core R.core where
  -- The naturality squares are the compatibilities of morphisms with the structure arrows, by
  -- definition of the induced functors on cores.
  functor := lift (forget L R).core
    (NatIso.ofComponents (fun E ↦ Core.isoMk (diagonal E.of).iso)
      fun f ↦ Core.hom_ext f.iso.hom.hom.comm)
  inverse :=
    { obj E := .mk (mk E.obj.obj.of E.obj.hom.iso)
      map f := .mk (isoMk f.hom.hom.iso (congrArg (fun g ↦ g.iso.hom) f.hom.comm)) }
  -- Both composites keep the underlying objects and isomorphisms, so the compatibilities with the
  -- structure arrows are those of identities in `C`.
  unitIso := NatIso.ofComponents
    (fun E ↦ Core.isoMk (isoMk (Iso.refl E.of.obj.obj)
      (Functor.comp_eq_map_comp_of_eq_id L E.of.obj.hom rfl (R.map_id _)).symm))
    fun f ↦ Core.hom_ext (hom_ext
      ((Category.comp_id f.iso.hom.hom.hom).trans (Category.id_comp f.iso.hom.hom.hom).symm))
  counitIso := NatIso.ofComponents
    (fun E ↦ isoMk (Iso.refl E.obj.obj)
      (Core.hom_ext (Functor.comp_eq_map_comp_of_eq_id L E.obj.hom.iso.hom rfl (R.map_id _)).symm))
    fun f ↦ hom_ext ((Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm)
  functor_unitIso_comp E := hom_ext (Core.hom_ext (Category.id_comp (𝟙 E.of.obj.obj)))

/-- The functor of `coreEquivalence` sends an object `X` with an isomorphism `L X ≅ R X` to the same
pair in the groupoids of isomorphisms. -/
@[simp]
theorem coreEquivalence_functor_obj (E : Core (IsoInserter L R)) :
    (coreEquivalence L R).functor.obj E =
      mk (L := L.core) (R := R.core) (.mk E.of.obj.obj) (Core.isoMk (diagonal E.of).iso) := (rfl)

/-- The functor of `coreEquivalence` keeps the underlying morphisms. -/
@[simp]
theorem coreEquivalence_functor_map_hom_hom_iso_hom {E F : Core (IsoInserter L R)} (f : E ⟶ F) :
    ((coreEquivalence L R).functor.map f).hom.hom.iso.hom = f.iso.hom.hom.hom := (rfl)

/-- The functor of `coreEquivalence` keeps the underlying objects and isomorphisms. -/
theorem coreEquivalence_functor_comp_forget :
    (coreEquivalence L R).functor ⋙ forget L.core R.core = (forget L R).core := (rfl)

/-- The inverse of `coreEquivalence` sends an object `X` with an isomorphism `L X ≅ R X` in the
groupoid of isomorphisms to the same pair. -/
@[simp]
theorem coreEquivalence_inverse_obj (E : IsoInserter L.core R.core) :
    (coreEquivalence L R).inverse.obj E = .mk (mk E.obj.obj.of E.obj.hom.iso) := (rfl)

/-- The inverse of `coreEquivalence` keeps the underlying morphisms. -/
@[simp]
theorem coreEquivalence_inverse_map_iso_hom_hom_hom {E F : IsoInserter L.core R.core} (f : E ⟶ F) :
    ((coreEquivalence L R).inverse.map f).iso.hom.hom.hom = f.hom.hom.iso.hom := (rfl)

/-- The inverse of `coreEquivalence` keeps the underlying objects and isomorphisms. -/
theorem coreEquivalence_inverse_comp_core_forget :
    (coreEquivalence L R).inverse ⋙ (forget L R).core = forget L.core R.core := (rfl)

/-- The unit of `coreEquivalence` is the identity on underlying objects. -/
@[simp]
theorem coreEquivalence_unitIso_hom_app_iso_hom_hom_hom (E : Core (IsoInserter L R)) :
    ((coreEquivalence L R).unitIso.hom.app E).iso.hom.hom.hom = 𝟙 E.of.obj.obj := (rfl)

/-- The inverse of the unit of `coreEquivalence` is the identity on underlying objects. -/
@[simp]
theorem coreEquivalence_unitIso_inv_app_iso_hom_hom_hom (E : Core (IsoInserter L R)) :
    ((coreEquivalence L R).unitIso.inv.app E).iso.hom.hom.hom = 𝟙 E.of.obj.obj := (rfl)

/-- The counit of `coreEquivalence` is the identity on underlying objects. -/
@[simp]
theorem coreEquivalence_counitIso_hom_app_hom_hom (E : IsoInserter L.core R.core) :
    ((coreEquivalence L R).counitIso.hom.app E).hom.hom = 𝟙 E.obj.obj := (rfl)

/-- The inverse of the counit of `coreEquivalence` is the identity on underlying objects. -/
@[simp]
theorem coreEquivalence_counitIso_inv_app_hom_hom (E : IsoInserter L.core R.core) :
    ((coreEquivalence L R).counitIso.inv.app E).hom.hom = 𝟙 E.obj.obj := (rfl)

end core

end CategoryTheory.Inserter.IsoInserter
