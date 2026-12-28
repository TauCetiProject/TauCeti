/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Map

/-!
# Composition of functors induced on filtered 2-colimits

The construction `TauCeti.CategoryTheory.FilteredTwoColimit.map` preserves identity and
composition of strong transformations strictly. Invertible modifications induce natural
isomorphisms. Together these give comparison isomorphisms for pullback functors defined
on representatives, for example on local systems on pro-spaces.
-/

public section

noncomputable section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F G H : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

/-- The identity strong transformation induces the identity functor. -/
@[simp] theorem map_id (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}) :
    map (𝟙 F) = 𝟭 (FilteredTwoColimit F) := by
  symm
  refine Functor.ext_of_iso (descUniqueIso (mapCocone (𝟙 F)) (𝟭 _)
    (fun j ↦ Iso.refl _) ?_) (fun _ ↦ rfl) ?_
  · intro i j a X
    rw [mapCocone_iso, mapCoconeIso_hom_app, StrongTrans.id_naturality_hom_app]
    dsimp only [Iso.refl, NatTrans.id_app]
    erw [(ι F j).map_id, Category.comp_id, Category.id_comp, Category.id_comp]
    rfl
  · rintro ⟨i, X⟩
    exact descUniqueIso_hom_app _ _ _ _ X

/-- The map of a composite strong transformation is the composite of the two maps. -/
@[simp] theorem map_comp (σ : F ⟶ G) (τ : G ⟶ H) :
    map (σ ≫ τ) = map σ ⋙ map τ := by
  symm
  refine Functor.ext_of_iso (descUniqueIso (mapCocone (σ ≫ τ)) (map σ ⋙ map τ)
    (fun j ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      dsimp only [Iso.refl]
      erw [Category.comp_id, Category.id_comp, Functor.comp_map, Functor.comp_map,
        map_map_ι_map, Functor.comp_map]
      exact map_map_ι_map τ _)) ?_) (fun _ ↦ rfl) ?_
  · intro i j a X
    dsimp only [NatIso.ofComponents, Iso.refl]
    erw [Category.comp_id, Category.id_comp]
    -- The compatibility square is the pasting law for the two naturality cells.
    simp only [Functor.comp_map, map_map_ιCompIso_hom_app, mapCocone_iso,
      mapCoconeIso_hom_app, StrongTrans.comp_naturality_hom_app]
    erw [(map τ).map_comp, map_map_ι_map, map_map_ιCompIso_hom_app, mapCocone_iso,
      mapCoconeIso_hom_app, (ι H j).map_comp, Category.assoc]
    rfl
  · rintro ⟨i, X⟩
    exact descUniqueIso_hom_app _ _ _ _ X

/-- An invertible modification gives a natural isomorphism of the induced functors. -/
def mapIso {σ τ : F ⟶ G} (e : σ ≅ τ) : map σ ≅ map τ :=
  descUniqueIso (mapCocone τ) (map σ)
    (fun j ↦ ιCompMapIso σ j ≪≫ Functor.isoWhiskerRight
      (Cat.Hom.toNatIso (StrongTrans.isoApp e (.mk j))) (ι G j)) (by
    intro i j a X
    have h := congrArg (ι G j).map (StrongTrans.app_comp_naturalityObjIso_hom e.hom a.toLoc X)
    have n := (ιCompIso (F := G) a).hom.naturality ((e.hom.as.app (.mk i)).toNatTrans.app X)
    simp only [Functor.comp_map] at n
    simp only [Functor.map_comp, StrongTrans.naturalityObjIso_hom] at h
    simp only [map_map_ιCompIso_hom_app, mapCocone_iso, mapCoconeIso_hom_app]
    erw [Iso.trans_hom, NatTrans.comp_app, ιCompMapIso_hom_app, Category.id_comp,
      Iso.trans_hom, NatTrans.comp_app, ιCompMapIso_hom_app, Category.id_comp]
    simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom]
    erw [Category.assoc]
    exact (congrArg (_ ≫ ·) n.symm).trans ((reassoc_of% h) _).symm)

/-- The forward comparison is represented by the component of the modification. -/
@[simp] theorem mapIso_hom_app {σ τ : F ⟶ G} (e : σ ≅ τ) (X : FilteredTwoColimit F) :
    (mapIso e).hom.app X =
      (ι G X.stage).map ((e.hom.as.app (.mk X.stage)).toNatTrans.app X.obj) := by
  obtain ⟨i, X⟩ := X
  unfold mapIso
  erw [descUniqueIso_hom_app, Iso.trans_hom, NatTrans.comp_app, ιCompMapIso_hom_app]
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Cat.Hom.toNatIso_hom,
    StrongTrans.isoApp_hom]
  exact Category.id_comp _

/-- The reverse comparison is represented by the inverse modification. -/
@[simp] theorem mapIso_inv_app {σ τ : F ⟶ G} (e : σ ≅ τ) (X : FilteredTwoColimit F) :
    (mapIso e).inv.app X =
      (ι G X.stage).map ((e.inv.as.app (.mk X.stage)).toNatTrans.app X.obj) := by
  obtain ⟨i, X⟩ := X
  unfold mapIso
  erw [descUniqueIso_inv_app, Iso.trans_inv, NatTrans.comp_app, ιCompMapIso_inv_app]
  simp only [Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Cat.Hom.toNatIso_inv,
    StrongTrans.isoApp_inv]
  exact Category.comp_id _

/-- To compare functors out of a filtered 2-colimit, give isomorphisms on objects
natural for stage morphisms and for the comparisons with later stages. -/
@[expose, simps! hom_app inv_app]
def isoOfStages {D : Type*} [Category* D] {A B : FilteredTwoColimit F ⥤ D}
    (e : ∀ X, A.obj X ≅ B.obj X)
    (stage : ∀ (i : J) {X Y : F.obj (.mk i)} (f : X ⟶ Y),
      A.map ((ι F i).map f) ≫ (e _).hom = (e _).hom ≫ B.map ((ι F i).map f))
    (comparison : ∀ {i j : J} (a : i ⟶ j) (X : F.obj (.mk i)),
      A.map ((ιCompIso a).hom.app X) ≫ (e _).hom =
        (e _).hom ≫ B.map ((ιCompIso a).hom.app X)) : A ≅ B :=
  NatIso.ofComponents e (by
    intro X Y f
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [homMk_eq_ιCompIso_comp]
    apply (cancel_epi (A.map ((ιCompIso a).hom.app X.obj))).mp
    erw [← Category.assoc, ← A.map_comp, Iso.hom_inv_id_app_assoc,
      ← Category.assoc, comparison, Category.assoc, ← B.map_comp, Iso.hom_inv_id_app_assoc,
      A.map_comp, B.map_comp, Category.assoc, comparison, ← Category.assoc, stage,
      Category.assoc]
    rfl)

end TauCeti.CategoryTheory.FilteredTwoColimit
