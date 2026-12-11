/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Category.Cat

import TauCeti.CategoryTheory.EssentialImage

/-!
# Extending a pseudofunctor along essentially surjective functors

Let `F : LocallyDiscrete B ⥤ᵖ Cat` be a pseudofunctor on a category `B`, and let
`T b : F b ⥤ D b` be essentially surjective functors. Suppose given functors `D b ⥤ D c` for the
arrows `b ⟶ c` of `B`, commuting with the functors of `F` through `T` up to isomorphism, and unit
and composition isomorphisms between them which are compatible with those of `F`. Then the `D b`
form a pseudofunctor and the `T b` a strong transformation to it: the coherence conditions can be
checked on the objects in the image of `T`, where they follow from those of `F`.

This constructs a pseudofunctor with the objects of `F` and new arrows. The Hom-sheafification of
`F` (`TauCeti.Stack.Prestackification.prestackification`) and the change-of-band prestack of a
banded gerbe (`CategoryTheory.Pseudofunctor.AbelianBanding.changeBandPrestack`) are examples.

## Main declarations

* `CategoryTheory.Pseudofunctor.EssSurjExtension`: the data described above.
* `CategoryTheory.Pseudofunctor.EssSurjExtension.pseudofunctor`: the resulting pseudofunctor, with
  its `mapComp'` isomorphisms computed at arbitrary factorizations.
* `CategoryTheory.Pseudofunctor.EssSurjExtension.strongTrans`: the strong transformation from `F`.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Category.{v} B]

/-- Essentially surjective functors `toObj b` out of the values of a pseudofunctor `F`, with
functors `map f` between their targets, and the unit, composition and comparison isomorphisms that
make the targets a pseudofunctor (`EssSurjExtension.pseudofunctor`) and the `toObj b` a strong
transformation to it (`EssSurjExtension.strongTrans`). No coherence between the unit and
composition isomorphisms is required: it follows from that of `F`. -/
structure EssSurjExtension (F : LocallyDiscrete B ⥤ᵖ Cat.{v', u'}) where
  /-- The new value at `b`. -/
  obj (b : B) : Cat.{v', u'}
  /-- The functor from the value of `F` to the new one. -/
  toObj (b : B) : F.obj (.mk b) ⥤ obj b
  essSurj_toObj (b : B) : (toObj b).EssSurj
  /-- The functors between the new values. -/
  map {b c : B} (f : b ⟶ c) : obj b ⥤ obj c
  /-- The unit isomorphisms. -/
  mapId (b : B) : map (𝟙 b) ≅ 𝟭 (obj b)
  /-- The composition isomorphisms, at arbitrary factorizations. -/
  mapComp {b c d : B} (f : b ⟶ c) (g : c ⟶ d) (fg : b ⟶ d) (h : f ≫ g = fg) :
    map fg ≅ map f ⋙ map g
  /-- The functors `toObj` commute with those of `F` and the new ones. -/
  toObjIso {b c : B} (f : b ⟶ c) : (F.map f.toLoc).toFunctor ⋙ toObj c ≅ toObj b ⋙ map f
  toObjIso_hom_app_comp_mapId_hom_app (b : B) (x : F.obj (.mk b)) :
    (toObjIso (𝟙 b)).hom.app x ≫ (mapId b).hom.app ((toObj b).obj x) =
      (toObj b).map ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.app x)
  toObjIso_hom_app_comp_mapComp_hom_app {b c d : B} (f : b ⟶ c) (g : c ⟶ d) (fg : b ⟶ d)
    (h : f ≫ g = fg) (x : F.obj (.mk b)) :
    (toObjIso fg).hom.app x ≫ (mapComp f g fg h).hom.app ((toObj b).obj x) =
      (toObj d).map ((F.mapComp' f.toLoc g.toLoc fg.toLoc
        (congrArg Quiver.Hom.toLoc h)).hom.toNatTrans.app x) ≫
          (toObjIso g).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
            (map g).map ((toObjIso f).hom.app x)

namespace EssSurjExtension

variable {F : LocallyDiscrete B ⥤ᵖ Cat.{v', u'}} (D : F.EssSurjExtension)

attribute [instance] essSurj_toObj

attribute [reassoc] toObjIso_hom_app_comp_mapId_hom_app toObjIso_hom_app_comp_mapComp_hom_app

section ofStrict

-- The binders are strict-implicit so that the arguments are not eta-expanded in the statements of
-- the projection lemmas: unification could not solve for eta-expanded proofs.
variable
  (obj : B → Cat.{v', u'}) (toObj : ∀ b, F.obj (.mk b) ⥤ obj b)
  (essSurj_toObj : ∀ b, (toObj b).EssSurj)
  (map : ∀ ⦃b c : B⦄, (b ⟶ c) → (obj b ⥤ obj c))
  (mapId : ∀ b, map (𝟙 b) ≅ 𝟭 (obj b))
  (mapComp : ∀ ⦃b c d : B⦄ (f : b ⟶ c) (g : c ⟶ d) (fg : b ⟶ d)
    (_ : f ≫ g = fg), map fg ≅ map f ⋙ map g)
  (hobj : ∀ ⦃b c : B⦄ (f : b ⟶ c) (x : F.obj (.mk b)),
    (map f).obj ((toObj b).obj x) = (toObj c).obj ((F.map f.toLoc).toFunctor.obj x))
  (hmap : ∀ ⦃b c : B⦄ (f : b ⟶ c) ⦃x y : F.obj (.mk b)⦄ (p : x ⟶ y),
    (toObj c).map ((F.map f.toLoc).toFunctor.map p) ≍ (map f).map ((toObj b).map p))
  (hId : ∀ b (x : F.obj (.mk b)), (mapId b).hom.app ((toObj b).obj x) ≍
    (toObj b).map ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.app x))
  (hComp : ∀ ⦃b c d : B⦄ (f : b ⟶ c) (g : c ⟶ d) (fg : b ⟶ d)
    (h : f ≫ g = fg) (x : F.obj (.mk b)), (mapComp f g fg h).hom.app ((toObj b).obj x) ≍
      (toObj d).map ((F.mapComp' f.toLoc g.toLoc fg.toLoc
        (congrArg Quiver.Hom.toLoc h)).hom.toNatTrans.app x))

/-- Construct an extension whose comparison isomorphisms come from equality on objects.
The arrow square makes these comparisons natural; the components of the unit and composition
isomorphisms on the image of `F` are required to be the images of those of `F`. These conditions
compare arrows whose endpoints agree by `hobj`, so they are heterogeneous equalities; when the
object equalities are reflexive, they are ordinary equalities and all comparison components are
identities. -/
-- The body is exposed so that the lemmas below are well typed: those on `toObj`, `map`, `mapId`,
-- `mapComp` and `toObjIso` equate terms whose types mention `(ofStrict ..).obj` and
-- `(ofStrict ..).map` on one side, and `obj` and `map` on the other.
@[expose] def ofStrict : F.EssSurjExtension where
  obj := obj
  toObj := toObj
  essSurj_toObj := essSurj_toObj
  map f := map f
  mapId := mapId
  mapComp f g fg h := mapComp f g fg h
  toObjIso f := NatIso.ofComponents (fun x ↦ eqToIso (hobj f x).symm) fun {x y} p ↦ by
    simp [(conj_eqToHom_iff_heq _ _ (hobj f x).symm (hobj f y).symm).2 (hmap f p)]
  toObjIso_hom_app_comp_mapId_hom_app b x := by
    simp only [NatIso.ofComponents_hom_app, eqToIso.hom,
      (conj_eqToHom_iff_heq _ _ (hobj (𝟙 b) x) rfl).2 (hId b x), eqToHom_trans_assoc,
      eqToHom_refl, Category.comp_id, Category.id_comp]
  toObjIso_hom_app_comp_mapComp_hom_app f g fg h x := by
    simp [(conj_eqToHom_iff_heq _ _ (hobj fg x)
      ((congrArg (map g).obj (hobj f x)).trans (hobj g _))).2 (hComp f g fg h x), eqToHom_map]

/-- The values of `ofStrict` are the given ones. -/
@[simp]
lemma ofStrict_obj (b : B) :
    (ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).obj b = obj b := (rfl)

/-- The comparison functors of `ofStrict` are the given ones. -/
@[simp]
lemma ofStrict_toObj (b : B) :
    (ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).toObj b =
      toObj b := (rfl)

/-- The functors between the values of `ofStrict` are the given ones. -/
@[simp]
lemma ofStrict_map {b c : B} (f : b ⟶ c) :
    (ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).map f =
      map f := (rfl)

/-- The unit isomorphisms of `ofStrict` are the given ones. -/
@[simp]
lemma ofStrict_mapId (b : B) :
    (ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).mapId b =
      mapId b := (rfl)

/-- The composition isomorphisms of `ofStrict` are the given ones. -/
@[simp]
lemma ofStrict_mapComp {b c d : B} (f : b ⟶ c) (g : c ⟶ d) (fg : b ⟶ d) (h : f ≫ g = fg) :
    (ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).mapComp f g fg h =
      mapComp f g fg h := (rfl)

/-- The comparison isomorphisms of `ofStrict` come from `hobj`. -/
@[simp]
lemma ofStrict_toObjIso_hom_app {b c : B} (f : b ⟶ c) (x : F.obj (.mk b)) :
    ((ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).toObjIso
      f).hom.app x = eqToHom (hobj f x).symm := (rfl)

/-- The inverse comparison isomorphisms of `ofStrict` come from `hobj`. -/
@[simp]
lemma ofStrict_toObjIso_inv_app {b c : B} (f : b ⟶ c) (x : F.obj (.mk b)) :
    ((ofStrict obj toObj essSurj_toObj map mapId mapComp hobj hmap hId hComp).toObjIso
      f).inv.app x = eqToHom (hobj f x) := (rfl)

end ofStrict

private lemma associativity {b₀ b₁ b₂ b₃ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
    (fg : b₀ ⟶ b₂) (gh : b₁ ⟶ b₃) (fgh : b₀ ⟶ b₃) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (y : D.obj b₀) :
    (D.mapComp fg h fgh hfgh).hom.app y ≫ (D.map h).map ((D.mapComp f g fg hfg).hom.app y) =
      (D.mapComp f gh fgh (by rw [← hgh, ← Category.assoc, hfg, hfgh])).hom.app y ≫
        (D.mapComp g h gh hgh).hom.app ((D.map f).obj y) := by
  have hfgh' : f ≫ gh = fgh := by rw [← hgh, ← Category.assoc, hfg, hfgh]
  refine NatTrans.congr_app (NatTrans.ext_of_essSurj (D.toObj _)
    (α := (D.mapComp fg h fgh hfgh).hom ≫ Functor.whiskerRight (D.mapComp f g fg hfg).hom (D.map h))
    (β := (D.mapComp f gh fgh hfgh').hom ≫ Functor.whiskerLeft (D.map f) (D.mapComp g h gh hgh).hom)
    fun x ↦ ?_) y
  have hF := congrArg (D.toObj b₃).map (F.mapComp'_hom_app_comp_map_mapComp'_hom_app f.toLoc
    g.toLoc h.toLoc fg.toLoc gh.toLoc fgh.toLoc (congrArg Quiver.Hom.toLoc hfg)
      (congrArg Quiver.Hom.toLoc hgh) (congrArg Quiver.Hom.toLoc hfgh)
        (congrArg Quiver.Hom.toLoc hfgh') x)
  have hh := (D.toObjIso h).hom.naturality ((F.mapComp' f.toLoc g.toLoc fg.toLoc
    (congrArg Quiver.Hom.toLoc hfg)).hom.toNatTrans.app x)
  have hgh' := (D.mapComp g h gh hgh).hom.naturality ((D.toObjIso f).hom.app x)
  simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj,
    Cat.Hom.comp_toFunctor] at hF hh hgh'
  rw [← cancel_epi ((D.toObjIso fgh).hom.app x)]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    toObjIso_hom_app_comp_mapComp_hom_app_assoc, ← Functor.map_comp,
    toObjIso_hom_app_comp_mapComp_hom_app]
  simp only [Functor.map_comp]
  rw [hgh', toObjIso_hom_app_comp_mapComp_hom_app_assoc]
  rw [← reassoc_of% hh]
  rw [reassoc_of% hF]

private lemma left_unitality {b c : B} (f : b ⟶ c) (y : D.obj b) :
    (D.mapComp (𝟙 b) f f (Category.id_comp f)).hom.app y ≫
      (D.map f).map ((D.mapId b).hom.app y) = 𝟙 _ := by
  have hf := Category.id_comp f
  refine NatTrans.congr_app (NatTrans.ext_of_essSurj (D.toObj _)
    (α := (D.mapComp (𝟙 b) f f hf).hom ≫ Functor.whiskerRight (D.mapId b).hom (D.map f))
    (β := 𝟙 (D.map f)) fun x ↦ ?_) y
  have hF := congrArg (D.toObj c).map (F.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 b).toLoc rfl
    f.toLoc (congrArg Quiver.Hom.toLoc hf) x)
  have hn := (D.toObjIso f).hom.naturality
    ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.app x)
  simp only [Functor.map_comp, Functor.map_id, Functor.comp_map] at hF hn
  rw [← cancel_epi ((D.toObjIso f).hom.app x)]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app,
    toObjIso_hom_app_comp_mapComp_hom_app_assoc, ← Functor.map_comp,
    toObjIso_hom_app_comp_mapId_hom_app]
  rw [← hn]
  rw [reassoc_of% hF]
  exact (Category.comp_id _).symm

private lemma right_unitality {b c : B} (f : b ⟶ c) (y : D.obj b) :
    (D.mapComp f (𝟙 c) f (Category.comp_id f)).hom.app y ≫
      (D.mapId c).hom.app ((D.map f).obj y) = 𝟙 _ := by
  have hf := Category.comp_id f
  refine NatTrans.congr_app (NatTrans.ext_of_essSurj (D.toObj _)
    (α := (D.mapComp f (𝟙 c) f hf).hom ≫ Functor.whiskerLeft (D.map f) (D.mapId c).hom)
    (β := 𝟙 (D.map f)) fun x ↦ ?_) y
  have hF := congrArg (D.toObj c).map (F.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 c).toLoc rfl
    f.toLoc (congrArg Quiver.Hom.toLoc hf) x)
  have hn := (D.mapId c).hom.naturality ((D.toObjIso f).hom.app x)
  simp only [Functor.map_comp, Functor.map_id, Functor.id_map, Functor.comp_obj] at hF hn
  rw [← cancel_epi ((D.toObjIso f).hom.app x)]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    toObjIso_hom_app_comp_mapComp_hom_app_assoc]
  rw [hn]
  rw [toObjIso_hom_app_comp_mapId_hom_app_assoc]
  rw [reassoc_of% hF]
  exact (Category.comp_id _).symm

/-- The pseudofunctor with the new values `D.obj b`. Its coherence conditions follow from those of
`F`, since the functors `D.toObj b` are essentially surjective. -/
-- The body is exposed so that the values and functors are definitionally `D.obj` and `D.map`.
@[expose] def pseudofunctor : LocallyDiscrete B ⥤ᵖ Cat.{v', u'} :=
  LocallyDiscrete.mkCatPseudofunctor D.map D.mapId D.mapComp (by exact D.associativity)
    (by exact D.left_unitality) (by exact D.right_unitality)

@[simp]
lemma pseudofunctor_obj (b : LocallyDiscrete B) : D.pseudofunctor.obj b = D.obj b.as := (rfl)

@[simp]
lemma pseudofunctor_map_toFunctor {b c : LocallyDiscrete B} (f : b ⟶ c) :
    (D.pseudofunctor.map f).toFunctor = D.map f.as := (rfl)

@[simp]
lemma pseudofunctor_mapId_hom_toNatTrans_app (b : LocallyDiscrete B) (x : D.obj b.as) :
    (D.pseudofunctor.mapId b).hom.toNatTrans.app x = (D.mapId b.as).hom.app x := (rfl)

@[simp]
lemma pseudofunctor_mapId_inv_toNatTrans_app (b : LocallyDiscrete B) (x : D.obj b.as) :
    (D.pseudofunctor.mapId b).inv.toNatTrans.app x = (D.mapId b.as).inv.app x := (rfl)

/-- The comparison isomorphisms `mapComp'` of `D.pseudofunctor` are those of `D`. -/
@[simp]
lemma pseudofunctor_mapComp'_hom_toNatTrans_app {b c d : LocallyDiscrete B} (f : b ⟶ c)
    (g : c ⟶ d) (fg : b ⟶ d) (h : f ≫ g = fg) (x : D.obj b.as) :
    (D.pseudofunctor.mapComp' f g fg h).hom.toNatTrans.app x =
      (D.mapComp f.as g.as fg.as (congrArg Discrete.as h)).hom.app x := by
  subst h
  rw [mapComp'_eq_mapComp]
  rfl

/-- The inverse comparison isomorphisms `mapComp'` of `D.pseudofunctor` are those of `D`. -/
@[simp]
lemma pseudofunctor_mapComp'_inv_toNatTrans_app {b c d : LocallyDiscrete B} (f : b ⟶ c)
    (g : c ⟶ d) (fg : b ⟶ d) (h : f ≫ g = fg) (x : D.obj b.as) :
    (D.pseudofunctor.mapComp' f g fg h).inv.toNatTrans.app x =
      (D.mapComp f.as g.as fg.as (congrArg Discrete.as h)).inv.app x := by
  subst h
  rw [mapComp'_eq_mapComp]
  rfl

/-- The strong transformation from `F` to `D.pseudofunctor`, with components the functors `D.toObj`
and naturality isomorphisms `D.toObjIso`. -/
-- The body is exposed so that the components are definitionally `D.toObj` and the naturality
-- isomorphisms `D.toObjIso`.
@[expose] def strongTrans : StrongTrans F D.pseudofunctor where
  app b := (D.toObj b.as).toCatHom
  naturality f := Cat.Hom.isoMk (D.toObjIso f.as)
  naturality_naturality η :=
    naturality_naturality_of_locallyDiscrete F D.pseudofunctor
      (fun b ↦ (D.toObj b.as).toCatHom) (fun f ↦ Cat.Hom.isoMk (D.toObjIso f.as)) η
  naturality_id b :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun x ↦ by
        rw [← F.mapId'_eq_mapId b]
        exact D.toObjIso_hom_app_comp_mapId_hom_app b.as x
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦ by
      rw [← F.mapComp'_eq_mapComp f g]
      exact D.toObjIso_hom_app_comp_mapComp_hom_app f.as g.as (f.as ≫ g.as) rfl x

@[simp]
lemma strongTrans_app_toFunctor (b : LocallyDiscrete B) :
    (D.strongTrans.app b).toFunctor = D.toObj b.as := (rfl)

@[simp]
lemma strongTrans_naturality_hom_toNatTrans_app {b c : LocallyDiscrete B} (f : b ⟶ c)
    (x : F.obj b) :
    (D.strongTrans.naturality f).hom.toNatTrans.app x = (D.toObjIso f.as).hom.app x := (rfl)

@[simp]
lemma strongTrans_naturality_inv_toNatTrans_app {b c : LocallyDiscrete B} (f : b ⟶ c)
    (x : F.obj b) :
    (D.strongTrans.naturality f).inv.toNatTrans.app x = (D.toObjIso f.as).inv.app x := (rfl)

end EssSurjExtension

end CategoryTheory.Pseudofunctor
