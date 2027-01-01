/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor

/-!
# Braided functors into a pseudofunctor with braided values

Let `F` be a monoidal pseudofunctor to `Cat` (`CategoryTheory.Pseudofunctor.IsMonoidal`) whose
values are braided monoidal categories and whose functors `F.map f` are braided, such as the modules
over a varying commutative ring with extension of scalars. For a braided monoidal category `C`, the
categories of strong braided monoidal functors `C ⥤ F.obj X` and monoidal natural transformations
form a pseudofunctor `CategoryTheory.Pseudofunctor.braidedFunctor F C`: a morphism `f : X ⟶ Y` acts
by composition with `F.map f`, and the unit and composition isomorphisms are those of `F`. For
modules over a varying ring, its values are the module-valued tensor functors on `C`, with their
base change.

## Main definitions

* `CategoryTheory.Pseudofunctor.braidedFunctor`: the pseudofunctor `X ↦ BraidedFunctor C (F.obj X)`.
* `CategoryTheory.Pseudofunctor.braidedFunctor.val`: an object of a fibre, as a braided functor.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory MonoidalCategory Functor.LaxMonoidal TauCeti

universe w v v' u u' v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] (F : B ⥤ᵖ Cat.{v', u'})
  [∀ X, MonoidalCategory (F.obj X)] [∀ X, BraidedCategory (F.obj X)]
  [∀ {X Y : B} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

variable {F C} in
private theorem isMonoidal_whiskerLeft_mapId {X : B} (ω : BraidedFunctor C (F.obj X)) :
    NatTrans.IsMonoidal (F₁ := ω.toFunctor ⋙ (F.map (𝟙 X)).toFunctor) (F₂ := ω.toFunctor)
      (Functor.whiskerLeft ω.toFunctor (F.mapId X).hom.toNatTrans) := by
  have := isMonoidal_mapId_hom (F := F) X
  have h : NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor
      (H := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans ≫ ω.toFunctor.rightUnitor.hom) := inferInstance
  -- The component of the right unitor at each object is an identity.
  rwa [show _ ≫ ω.toFunctor.rightUnitor.hom = _ from Category.comp_id _] at h

variable {F C} in
private theorem isMonoidal_whiskerLeft_mapComp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : BraidedFunctor C (F.obj X)) :
    NatTrans.IsMonoidal (F₁ := ω.toFunctor ⋙ (F.map (f ≫ g)).toFunctor)
      (F₂ := (ω.toFunctor ⋙ (F.map f).toFunctor) ⋙ (F.map g).toFunctor)
      (Functor.whiskerLeft ω.toFunctor (F.mapComp f g).hom.toNatTrans) := by
  have := isMonoidal_mapComp_hom (F := F) f g
  have h : NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor
      (H := (F.map f).toFunctor ⋙ (F.map g).toFunctor) (F.mapComp f g).hom.toNatTrans ≫
        (Functor.associator ω.toFunctor (F.map f).toFunctor (F.map g).toFunctor).inv) :=
    inferInstance
  -- The component of the associator at each object is an identity.
  rwa [show _ ≫ (Functor.associator ω.toFunctor _ _).inv = _ from Category.comp_id _] at h

/-- **The pseudofunctor of braided functors into a pseudofunctor.** For a monoidal pseudofunctor `F`
with braided values and braided functors `F.map f`, it sends `X` to the category of strong braided
monoidal functors from `C` to `F.obj X`, and `f` to composition with `F.map f`. -/
-- Exposed because the statements about its fibres use that they are categories of braided functors.
@[expose, simps obj map]
def braidedFunctor : B ⥤ᵖ Cat where
  obj X := Cat.of (BraidedFunctor C (F.obj X))
  map f := (BraidedFunctor.whiskeringRight C (.of (F.map f).toFunctor)).toCatHom
  map₂ η := NatTrans.toCatHom₂
    { app ω :=
        { hom := Functor.whiskerLeft ω.toFunctor (F.map₂ η).toNatTrans
          isMonoidal := by
            have := IsMonoidal.isMonoidal_map₂ (F := F) η
            exact inferInstanceAs
              (NatTrans.IsMonoidal (Functor.whiskerLeft ω.toFunctor (F.map₂ η).toNatTrans)) }
      naturality ω ω' φ := BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
        (F.map₂ η).toNatTrans.naturality (φ.hom.app X) }
  mapId X := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun ω ↦ @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (ω.comp (.of (F.map (𝟙 X)).toFunctor)) ω
      (Functor.isoWhiskerLeft ω.toFunctor (Cat.Hom.toNatIso (F.mapId X)))
      (by exact isMonoidal_whiskerLeft_mapId ω))
    fun φ ↦ BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      (F.mapId X).hom.toNatTrans.naturality (φ.hom.app A)
  mapComp f g := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun ω ↦ @BraidedFunctor.isoMk _ _ _ _ _ _ _ _ (ω.comp (.of (F.map (f ≫ g)).toFunctor))
      ((ω.comp (.of (F.map f).toFunctor)).comp (.of (F.map g).toFunctor))
      (Functor.isoWhiskerLeft ω.toFunctor (Cat.Hom.toNatIso (F.mapComp f g)))
      (by exact isMonoidal_whiskerLeft_mapComp f g ω))
    fun φ ↦ BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      (F.mapComp f g).hom.toNatTrans.naturality (φ.hom.app A)
  map₂_id f := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_id f)
  map₂_comp η θ := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_comp η θ)
  map₂_whisker_left f _ _ η := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_whisker_left f η)
  map₂_whisker_right η h := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_whisker_right η h)
  map₂_associator f g h := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_associator f g h)
  map₂_left_unitor f := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_left_unitor f)
  map₂_right_unitor f := by
    ext ω : 3
    exact BraidedFunctor.hom_ext <| NatTrans.ext <| funext fun A ↦
      congrArg (fun t ↦ t.toNatTrans.app (ω.obj A)) (F.map₂_right_unitor f)

variable {F C} in
/-- An object of the fibre of `F.braidedFunctor C` over `X`, read as a braided functor. -/
abbrev braidedFunctor.val {X : B} (ω : (F.braidedFunctor C).obj X) : BraidedFunctor C (F.obj X) :=
  ω

section

variable {F C} {X Y Z : B}

/-- The components of the `2`-morphisms of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_map₂_app_hom_app {f g : X ⟶ Y} (η : f ⟶ g)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).map₂ η).toNatTrans.app ω).hom.app A =
      (F.map₂ η).toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the unit isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapId_hom_app_hom_app (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapId X).hom.toNatTrans.app ω).hom.app A =
      (F.mapId X).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the inverse unit isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapId_inv_app_hom_app (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapId X).inv.toNatTrans.app ω).hom.app A =
      (F.mapId X).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the composition isomorphism of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapComp_hom_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp f g).hom.toNatTrans.app ω).hom.app A =
      (F.mapComp f g).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the inverse composition isomorphism of `F.braidedFunctor C` are those of
`F`. -/
@[simp]
theorem braidedFunctor_mapComp_inv_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp f g).inv.toNatTrans.app ω).hom.app A =
      (F.mapComp f g).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) :=
  rfl

/-- The components of the comparison `mapComp'` of `F.braidedFunctor C` are those of `F`. -/
@[simp]
theorem braidedFunctor_mapComp'_hom_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp' f g fg h).hom.toNatTrans.app ω).hom.app A =
      (F.mapComp' f g fg h).hom.toNatTrans.app ((braidedFunctor.val ω).obj A) := by
  subst h
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact braidedFunctor_mapComp_hom_app_hom_app f g ω A

/-- The components of the inverse comparison `mapComp'` of `F.braidedFunctor C` are those of
`F`. -/
@[simp]
theorem braidedFunctor_mapComp'_inv_app_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (h : f ≫ g = fg) (ω : (F.braidedFunctor C).obj X) (A : C) :
    (((F.braidedFunctor C).mapComp' f g fg h).inv.toNatTrans.app ω).hom.app A =
      (F.mapComp' f g fg h).inv.toNatTrans.app ((braidedFunctor.val ω).obj A) := by
  subst h
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact braidedFunctor_mapComp_inv_app_hom_app f g ω A

end

end CategoryTheory.Pseudofunctor
