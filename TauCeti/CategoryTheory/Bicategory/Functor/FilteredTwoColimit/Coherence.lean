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
  refine Functor.ext_of_iso (isoOfStages (fun _ ↦ Iso.refl _) ?_ ?_) (fun _ ↦ rfl) ?_
  · intro i X Y f
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp, map_map_ι_map, map_map_ι_map, Functor.comp_map]
    exact (map_map_ι_map τ _).symm
  · intro i j a X
    dsimp only [Iso.refl, Functor.comp_map]
    erw [Category.comp_id, Category.id_comp]
    -- The compatibility square is the pasting law for the two naturality cells.
    simp only [map_map_ιCompIso_hom_app, StrongTrans.comp_naturality_hom_app]
    erw [(map τ).map_comp, map_map_ι_map, map_map_ιCompIso_hom_app,
      (ι H j).map_comp, Category.assoc]
    rfl
  · intro X
    erw [isoOfStages_hom_app]
    rfl

/-- An invertible modification gives a natural isomorphism of the induced functors. -/
def mapIso {σ τ : F ⟶ G} (e : σ ≅ τ) : map σ ≅ map τ :=
  isoOfStages (fun X ↦ (ι G X.stage).mapIso
    ((Cat.Hom.toNatIso (StrongTrans.isoApp e (.mk X.stage))).app X.obj)) (by
    intro i X Y f
    have h := congrArg (ι G i).map ((e.hom.as.app (.mk i)).toNatTrans.naturality f)
    rw [Functor.map_comp, Functor.map_comp] at h
    rw [map_map_ι_map, map_map_ι_map]
    simp only [Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom]
    exact h) (by
    intro i j a X
    have h := congrArg (ι G j).map (StrongTrans.app_comp_naturalityObjIso_hom e.hom a.toLoc X)
    have n := (ιCompIso (F := G) a).hom.naturality ((e.hom.as.app (.mk i)).toNatTrans.app X)
    simp only [Functor.comp_map] at n
    simp only [Functor.map_comp, StrongTrans.naturalityObjIso_hom] at h
    simp only [map_map_ιCompIso_hom_app, Functor.mapIso_hom, Iso.app_hom,
      Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom]
    erw [Category.assoc]
    exact (congrArg (_ ≫ ·) n.symm).trans ((reassoc_of% h) _).symm)

/-- The forward comparison is represented by the component of the modification. -/
@[simp] theorem mapIso_hom_app {σ τ : F ⟶ G} (e : σ ≅ τ) (X : FilteredTwoColimit F) :
    (mapIso e).hom.app X =
      (ι G X.stage).map ((e.hom.as.app (.mk X.stage)).toNatTrans.app X.obj) := by
  unfold mapIso
  generalize_proofs hstage hcomp
  erw [isoOfStages_hom_app _ hstage hcomp, Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
    StrongTrans.isoApp_hom]

/-- The reverse comparison is represented by the inverse modification. -/
@[simp] theorem mapIso_inv_app {σ τ : F ⟶ G} (e : σ ≅ τ) (X : FilteredTwoColimit F) :
    (mapIso e).inv.app X =
      (ι G X.stage).map ((e.inv.as.app (.mk X.stage)).toNatTrans.app X.obj) := by
  unfold mapIso
  generalize_proofs hstage hcomp
  erw [isoOfStages_inv_app _ hstage hcomp, Functor.mapIso_inv, Iso.app_inv, Cat.Hom.toNatIso_inv,
    StrongTrans.isoApp_inv]

end TauCeti.CategoryTheory.FilteredTwoColimit
