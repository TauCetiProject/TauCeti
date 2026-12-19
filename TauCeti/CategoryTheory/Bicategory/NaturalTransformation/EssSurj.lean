/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Category.Cat

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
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
* `CategoryTheory.Pseudofunctor.EssSurjExtension.lift`: lifting a strong transformation from `F`
  along the extension using compatible functors on its new values, with its components
  (`lift_app_toFunctor`, `lift_naturality_hom_toNatTrans_app`) and its restriction
  `strongTransCompLiftIso`.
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
      (D.mapComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app y ≫
        (D.mapComp g h gh hgh).hom.app ((D.map f).obj y) := by
  have hfgh' := Category.comp_eq_of_comp_eq hfg hgh hfgh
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

section Lift

open scoped Pseudofunctor.StrongTrans

variable {G : LocallyDiscrete B ⥤ᵖ Cat.{v', u'}} (ψ : F ⟶ G)
  (L : ∀ a : LocallyDiscrete B, D.obj a.as ⥤ G.obj a)
  (N : ∀ ⦃a b : LocallyDiscrete B⦄ (f : a ⟶ b),
    D.map f.as ⋙ L b ≅ L a ⋙ (G.map f).toFunctor)
  (e : ∀ a : LocallyDiscrete B, D.toObj a.as ⋙ L a ≅ (ψ.app a).toFunctor)
  (h : ∀ ⦃a b : LocallyDiscrete B⦄ (f : a ⟶ b) (x : F.obj a),
    (e b).hom.app ((F.map f).toFunctor.obj x) ≫ (ψ.naturality f).hom.toNatTrans.app x =
      (L b).map ((D.toObjIso f.as).hom.app x) ≫ (N f).hom.app ((D.toObj a.as).obj x) ≫
        (G.map f).toFunctor.map ((e a).hom.app x))

include h in
private lemma lift_naturality_id (a : LocallyDiscrete B) (y : D.obj a.as) :
    (N (𝟙 a)).hom.app y ≫ (G.mapId a).hom.toNatTrans.app ((L a).obj y) =
      (L a).map ((D.mapId a.as).hom.app y) := by
  refine NatTrans.congr_app (NatTrans.ext_of_essSurj (D.toObj a.as)
    (α := (N (𝟙 a)).hom ≫ Functor.whiskerLeft (L a) (G.mapId a).hom.toNatTrans)
    (β := Functor.whiskerRight (D.mapId a.as).hom (L a)) fun x ↦ ?_) y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← cancel_epi ((L a).map ((D.toObjIso (𝟙 a.as)).hom.app x)),
    ← cancel_mono ((e a).hom.app x)]
  simp only [Category.assoc]
  have hi := (G.mapId a).hom.toNatTrans.naturality ((e a).hom.app x)
  simp only [Functor.comp_obj, Cat.Hom.id_toFunctor, Functor.id_map] at hi
  have hψ := StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app ψ (𝟙 a) rfl x
  simp only [mapId'_eq_mapId] at hψ
  have he := (e a).hom.naturality ((F.mapId a).hom.toNatTrans.app x)
  simp only [Functor.comp_map] at he
  rw [← hi]
  have hh := h (𝟙 a) x
  simp only [← Category.assoc] at hh ⊢
  -- The identity on `a` restricts definitionally to the identity on `a.as`.
  erw [← hh, Category.assoc, hψ, ← he]
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    D.toObjIso_hom_app_comp_mapId_hom_app, Cat.Hom.id_toFunctor, Functor.id_obj]
  -- The source comparison is written at `(𝟙 a.as).toLoc` in the extension data.
  erw [mapId'_eq_mapId]
  rfl

include h in
private lemma lift_naturality_comp {a b c : LocallyDiscrete B} (f : a ⟶ b) (g : b ⟶ c)
    (y : D.obj a.as) :
    (N (f ≫ g)).hom.app y ≫ (G.mapComp f g).hom.toNatTrans.app ((L a).obj y) =
      (L c).map ((D.mapComp f.as g.as (f ≫ g).as rfl).hom.app y) ≫
        (N g).hom.app ((D.map f.as).obj y) ≫ (G.map g).toFunctor.map ((N f).hom.app y) := by
  refine NatTrans.congr_app (NatTrans.ext_of_essSurj (D.toObj a.as)
    (α := (N (f ≫ g)).hom ≫ Functor.whiskerLeft (L a) (G.mapComp f g).hom.toNatTrans)
    (β := Functor.whiskerRight (D.mapComp f.as g.as (f ≫ g).as rfl).hom (L c) ≫
      Functor.whiskerLeft (D.map f.as) (N g).hom ≫
        Functor.whiskerRight (N f).hom (G.map g).toFunctor) fun x ↦ ?_) y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← cancel_epi ((L c).map ((D.toObjIso (f ≫ g).as).hom.app x)),
    ← cancel_mono ((G.map g).toFunctor.map ((G.map f).toFunctor.map ((e a).hom.app x)))]
  simp only [Category.assoc]
  have hc := (G.mapComp f g).hom.toNatTrans.naturality ((e a).hom.app x)
  simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, Functor.comp_map] at hc
  rw [← hc]
  have hh := h (f ≫ g) x
  simp only [← Category.assoc] at hh ⊢
  rw [← hh]
  -- The endpoints of the composite naturality cell unfold to the composite functors.
  refine (Category.assoc _ _ _).trans ?_
  have hψ := congrArg (· ≫ (G.mapComp f g).hom.toNatTrans.app ((ψ.app a).toFunctor.obj x))
    (StrongTrans.naturality_comp_hom_app ψ f g x)
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] at hψ
  have hg := reassoc_of% h g ((F.map f).toFunctor.obj x)
  -- The composite functors in these naturality equations give the component endpoints.
  erw [hψ, ← (e c).hom.naturality_assoc, Functor.comp_map]
  rw [hg]
  -- Reassociate after expanding the square at `g`, identifying the fibre of `F.map g`
  -- with that of `F.map g.as.toLoc`.
  repeat' erw [Category.assoc]
  erw [Category.comp_id]
  have hf := congrArg (G.map g).toFunctor.map (h f x)
  simp only [Functor.map_comp] at hf
  rw [hf]
  have hn := (N g).hom.naturality ((D.toObjIso f.as).hom.app x)
  simp only [Functor.comp_map] at hn
  -- The arrows of `L c` here have endpoints in the fibre of `F.map f`, while `hn` and the
  -- comparisons of `D` are stated at `F.map f.as.toLoc`; `f.as.toLoc` unfolds to `f`.
  erw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hn,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  have hext := D.toObjIso_hom_app_comp_mapComp_hom_app f.as g.as (f ≫ g).as rfl x
  -- `hext` is stated at `F.mapComp' f.as.toLoc g.as.toLoc (f ≫ g).as.toLoc`, whose composite
  -- unfolds to `f.as.toLoc ≫ g.as.toLoc`, as `mapComp'_eq_mapComp` requires.
  erw [mapComp'_eq_mapComp] at hext
  simp only [← Category.assoc] at hext
  -- `hext` is now at `F.mapComp f.as.toLoc g.as.toLoc`, which is `F.mapComp f g` by unfolding
  -- `toLoc` and `as`.
  erw [← hext, Functor.map_comp, Category.assoc]
  -- The two sides differ only in implicit endpoints at `F.map f` and `F.map f.as.toLoc`.
  rfl

/-- Fibre functors with naturality isomorphisms lift a transformation out of `F` when
their comparison with that transformation commutes with the naturality isomorphisms.
Essential surjectivity makes the unit and composition laws follow from the laws of `ψ`. -/
-- The body is exposed so that the components are definitionally `L` with naturality cells `N`.
@[expose] def lift
    (hLift : ∃ (ψ : F ⟶ G) (e : ∀ a : LocallyDiscrete B, D.toObj a.as ⋙ L a ≅ (ψ.app a).toFunctor),
      ∀ ⦃a b : LocallyDiscrete B⦄ (f : a ⟶ b) (x : F.obj a),
        (e b).hom.app ((F.map f).toFunctor.obj x) ≫ (ψ.naturality f).hom.toNatTrans.app x =
          (L b).map ((D.toObjIso f.as).hom.app x) ≫ (N f).hom.app ((D.toObj a.as).obj x) ≫
            (G.map f).toFunctor.map ((e a).hom.app x)) :
    D.pseudofunctor ⟶ G where
  app a := (L a).toCatHom
  naturality f := Cat.Hom.isoMk (N f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete D.pseudofunctor G
    (fun a ↦ (L a).toCatHom) (fun f ↦ Cat.Hom.isoMk (N f)) η
  naturality_id a := Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
    _ _ _ (by
      obtain ⟨ψ, e, h⟩ := hLift
      exact lift_naturality_id D ψ L N e h a)
  naturality_comp f g := Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
    _ _ _ _ _ (by
      obtain ⟨ψ, e, h⟩ := hLift
      exact lift_naturality_comp D ψ L N e h f g)

variable {L N} in
/-- The components of the lift are the given functors `L`. -/
@[simp]
lemma lift_app_toFunctor (hLift) (a : LocallyDiscrete B) :
    ((D.lift L N hLift).app a).toFunctor = L a := (rfl)

variable {L N} in
/-- The naturality isomorphisms of the lift are the given isomorphisms `N`. -/
@[simp]
lemma lift_naturality_hom_toNatTrans_app (hLift) {a b : LocallyDiscrete B} (f : a ⟶ b)
    (y : D.obj a.as) :
    ((D.lift L N hLift).naturality f).hom.toNatTrans.app y = (N f).hom.app y := (rfl)

variable {L N} in
/-- The inverse naturality isomorphisms of the lift are the inverses of `N`. -/
@[simp]
lemma lift_naturality_inv_toNatTrans_app (hLift) {a b : LocallyDiscrete B} (f : a ⟶ b)
    (y : D.obj a.as) :
    ((D.lift L N hLift).naturality f).inv.toNatTrans.app y = (N f).inv.app y := (rfl)

/-- The lift restricts along `D.strongTrans` to the original transformation, via `e`. -/
def strongTransCompLiftIso : D.strongTrans ≫ D.lift L N ⟨ψ, e, h⟩ ≅ ψ :=
  StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (e a))
    fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
      rw [StrongTrans.comp_naturality_hom_app]
      -- The component functors of `D.strongTrans` and the lift reduce to `D.toObj` and `L`.
      exact (h f x).trans (Category.assoc _ _ _).symm

/-- The components of the restriction isomorphism are the given comparisons. -/
@[simp]
lemma strongTransCompLiftIso_hom_app (a : LocallyDiscrete B) (x : F.obj a) :
    ((D.strongTransCompLiftIso ψ L N e h).hom.as.app a).toNatTrans.app x =
      (e a).hom.app x := (rfl)

/-- The components of the inverse restriction isomorphism are the inverse comparisons. -/
@[simp]
lemma strongTransCompLiftIso_inv_app (a : LocallyDiscrete B) (x : F.obj a) :
    ((D.strongTransCompLiftIso ψ L N e h).inv.as.app a).toNatTrans.app x =
      (e a).inv.app x := (rfl)

end Lift

end EssSurjExtension

end CategoryTheory.Pseudofunctor
