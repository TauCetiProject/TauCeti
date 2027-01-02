/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject

/-!
# Strong transformations to the pseudofunctor of a groupoid object

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`, and
let `GroupoidObject.toPseudofunctor G` be the pseudofunctor `U ↦ (X(U), R(U))` of its groupoids of
sections. All its coherence isomorphisms are identity arrows, that is, their underlying sections of
`R` are of the form `e x`. This file uses this to build strong transformations to it from functors
between the fibres that commute strictly with restriction, and applies it to the inclusion of the
objects.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.strongTransMk`: the strong transformation to the
  pseudofunctor of `G` given by functors that commute strictly with restriction.
* `TauCeti.CategoryTheory.GroupoidObject.strongTransIsoMk`: the isomorphism between two strong
  transformations to the pseudofunctor of `G` with the same underlying sections.
* `TauCeti.CategoryTheory.GroupoidObject.ofObjects G`: the strong transformation from the discrete
  pseudofunctor of `X` to the pseudofunctor of `G`, the identity on objects.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}

/-- The unit comparisons of the pseudofunctor of `G` are identity arrows. -/
@[simp]
lemma toPseudofunctor_mapId_hom_app_arr {a : LocallyDiscrete Cᵒᵖ}
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapId a).hom.toNatTrans.app x).arr =
      G.e.app a.as (((toPseudofunctor.{w'} G).map (𝟙 a)).toFunctor.obj x).as := by
  rw [toPseudofunctor_mapId, eqToIso.hom]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ x)).trans (toPseudofunctor_eqToHom_arr _)

/-- The unit comparisons `mapId'` of the pseudofunctor of `G` along a morphism equal to an identity
are identity arrows. -/
@[simp]
lemma toPseudofunctor_mapId'_hom_app_arr {a : LocallyDiscrete Cᵒᵖ} (u : a ⟶ a) (hu : u = 𝟙 a)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapId' u hu).hom.toNatTrans.app x).arr =
      G.e.app a.as (((toPseudofunctor.{w'} G).map u).toFunctor.obj x).as := by
  subst hu
  rw [mapId'_eq_mapId]
  exact toPseudofunctor_mapId_hom_app_arr x

/-- The composition comparisons of the pseudofunctor of `G` are identity arrows. -/
@[simp]
lemma toPseudofunctor_mapComp_hom_app_arr {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).mapComp f g).hom.toNatTrans.app x).arr =
      G.e.app c.as (((toPseudofunctor.{w'} G).map (f ≫ g)).toFunctor.obj x).as := by
  rw [← mapComp'_eq_mapComp, toPseudofunctor_mapComp', eqToIso.hom]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ x)).trans (toPseudofunctor_eqToHom_arr _)

/-- The 2-morphisms of the pseudofunctor of `G` given by equalities of arrows are identity
arrows. -/
@[simp]
lemma toPseudofunctor_map₂_app_arr {a b : LocallyDiscrete Cᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (((toPseudofunctor.{w'} G).map₂ η).toNatTrans.app x).arr =
      G.e.app b.as (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as := by
  obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
  rw [Subsingleton.elim η (𝟙 f), PrelaxFunctor.map₂_id]
  exact toPseudofunctor_id_arr _

/-- Precomposition with an identity arrow does not change the underlying arrow. -/
lemma toPseudofunctor_comp_arr_of_left {a : LocallyDiscrete Cᵒᵖ}
    {x y z : (toPseudofunctor.{w'} G).obj a} {φ : x ⟶ y} (ψ : y ⟶ z)
    (hφ : φ.arr = G.e.app a.as x.as) : (φ ≫ ψ).arr = ψ.arr := by
  simp [hφ]

/-- Postcomposition with an identity arrow does not change the underlying arrow. -/
lemma toPseudofunctor_comp_arr_of_right {a : LocallyDiscrete Cᵒᵖ}
    {x y z : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) {ψ : y ⟶ z}
    (hψ : ψ.arr = G.e.app a.as y.as) : (φ ≫ ψ).arr = φ.arr := by
  simp [hψ]

/-- The source and target of an identity arrow have the same underlying section of `X`. -/
lemma as_eq_of_arr_eq {a : LocallyDiscrete Cᵒᵖ} {x y : (toPseudofunctor.{w'} G).obj a} {φ : x ⟶ y}
    (hφ : φ.arr = G.e.app a.as x.as) : x.as = y.as := by
  rw [← φ.t_arr, hφ, G.t_e]

/-- The pullback of an identity arrow is an identity arrow. -/
lemma toPseudofunctor_map_map_arr_of_eq {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    {x y : (toPseudofunctor.{w'} G).obj a} {φ : x ⟶ y} (hφ : φ.arr = G.e.app a.as x.as) :
    (((toPseudofunctor.{w'} G).map f).toFunctor.map φ).arr =
      G.e.app b.as (((toPseudofunctor.{w'} G).map f).toFunctor.obj x).as := by
  rw [toPseudofunctor_map_map_arr, toPseudofunctor_map_obj_as, hφ, NatTrans.naturality_apply]

section StrongTransMk

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}
  (app : ∀ a, F.obj a ⥤ (toPseudofunctor.{w'} G).obj a)
  (hobj : ∀ ⦃a b : LocallyDiscrete Cᵒᵖ⦄ (f : a ⟶ b) (M : F.obj a),
    ((app b).obj ((F.map f).toFunctor.obj M)).as = G.X.map f.as ((app a).obj M).as)
  (hmap : ∀ ⦃a b : LocallyDiscrete Cᵒᵖ⦄ (f : a ⟶ b) ⦃M N : F.obj a⦄ (φ : M ⟶ N),
    ((app b).map ((F.map f).toFunctor.map φ)).arr = G.R.map f.as ((app a).map φ).arr)

include hobj in
omit hmap in
private lemma strongTransMk_obj_eq {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a) :
    (app b).obj ((F.map f).toFunctor.obj M) =
      ((toPseudofunctor.{w'} G).map f).toFunctor.obj ((app a).obj M) :=
  Fiber.ext ((hobj f M).trans (toPseudofunctor_map_obj_as f ((app a).obj M)).symm)

/-- The naturality isomorphisms of `strongTransMk`: identities between equal objects. -/
def strongTransMkNatIso {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    (F.map f).toFunctor ⋙ app b ≅ app a ⋙ ((toPseudofunctor.{w'} G).map f).toFunctor :=
  NatIso.ofComponents (fun M ↦ eqToIso (strongTransMk_obj_eq app hobj f M)) (fun {M N} φ ↦
    Fiber.hom_ext <| (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_eqToHom_arr
      (strongTransMk_obj_eq app hobj f N))).trans <| (hmap f φ).trans <|
        (toPseudofunctor_map_map_arr f ((app a).map φ)).symm.trans
          (toPseudofunctor_comp_arr_of_left _ (toPseudofunctor_eqToHom_arr
            (strongTransMk_obj_eq app hobj f M))).symm)

/-- The naturality isomorphisms used in `strongTransMk` are identity arrows. -/
lemma strongTransMkNatIso_hom_app_arr {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a) :
    ((strongTransMkNatIso app hobj hmap f).hom.app M).arr =
      G.e.app b.as ((app b).obj ((F.map f).toFunctor.obj M)).as :=
  toPseudofunctor_eqToHom_arr (strongTransMk_obj_eq app hobj f M)

variable (hid : ∀ ⦃a : LocallyDiscrete Cᵒᵖ⦄ (M : F.obj a),
    ((app a).map ((F.mapId a).hom.toNatTrans.app M)).arr =
      G.e.app a.as ((app a).obj ((F.map (𝟙 a)).toFunctor.obj M)).as)
  (hcomp : ∀ ⦃a b c : LocallyDiscrete Cᵒᵖ⦄ (f : a ⟶ b) (g : b ⟶ c) (M : F.obj a),
    ((app c).map ((F.mapComp f g).hom.toNatTrans.app M)).arr =
      G.e.app c.as ((app c).obj ((F.map (f ≫ g)).toFunctor.obj M)).as)

/-- Build a strong transformation to the pseudofunctor of `G` from functors between the fibres that
commute strictly with restriction, on objects and on morphisms, and send the comparison isomorphisms
of the source to identity arrows. Its naturality isomorphisms are identity arrows. -/
-- The body is exposed so that the component formulas below typecheck.
@[expose] def strongTransMk : F ⟶ toPseudofunctor.{w'} G where
  app a := (app a).toCatHom
  naturality f := Cat.Hom.isoMk (strongTransMkNatIso app hobj hmap f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete F (toPseudofunctor.{w'} G)
    (fun a ↦ (app a).toCatHom) (fun f ↦ Cat.Hom.isoMk (strongTransMkNatIso app hobj hmap f)) η
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun M ↦ Fiber.hom_ext <|
        (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_mapId_hom_app_arr _)).trans
          ((strongTransMkNatIso_hom_app_arr app hobj hmap (𝟙 a) M).trans (hid M).symm)
  -- Both sides are identity arrows of `G`. On the left, the comparison `mapComp` (an identity
  -- arrow) is absorbed by the identity arrow of the naturality isomorphism at `f ≫ g`. On the
  -- right, the image of `mapComp` (an identity arrow, by `hcomp`) absorbs the naturality
  -- isomorphisms at `f` and `g`. The goals are only type-correct up to unfolding the fibres of
  -- the pseudofunctors, so the steps are composed as terms rather than with `rw`.
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      fun M ↦ Fiber.hom_ext <|
        (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_mapComp_hom_app_arr f g _)).trans <|
          (strongTransMkNatIso_hom_app_arr app hobj hmap (f ≫ g) M).trans <| Eq.symm <|
            (toPseudofunctor_comp_arr_of_left _ (hcomp f g M)).trans <|
              (toPseudofunctor_comp_arr_of_right _ (toPseudofunctor_map_map_arr_of_eq g
                (strongTransMkNatIso_hom_app_arr app hobj hmap f M))).trans <|
                (strongTransMkNatIso_hom_app_arr app hobj hmap g _).trans <|
                  congrArg _ (as_eq_of_arr_eq (hcomp f g M)).symm

/-- The components of `strongTransMk` are the given functors. -/
@[simp]
lemma strongTransMk_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((strongTransMk app hobj hmap hid hcomp).app a).toFunctor = app a :=
  (rfl)

/-- The naturality isomorphisms of `strongTransMk` are identity arrows. -/
@[simp]
lemma strongTransMk_naturality_hom_toNatTrans_app_arr {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (M : F.obj a) :
    (((strongTransMk app hobj hmap hid hcomp).naturality f).hom.toNatTrans.app M).arr =
      G.e.app b.as ((app b).obj ((F.map f).toFunctor.obj M)).as :=
  strongTransMkNatIso_hom_app_arr app hobj hmap f M

end StrongTransMk

section StrongTransIsoMk

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} {α β : F ⟶ toPseudofunctor.{w'} G}
  (hobj : ∀ (a : LocallyDiscrete Cᵒᵖ) (M : F.obj a),
    ((α.app a).toFunctor.obj M).as = ((β.app a).toFunctor.obj M).as)
  (hmap : ∀ (a : LocallyDiscrete Cᵒᵖ) {M N : F.obj a} (φ : M ⟶ N),
    ((α.app a).toFunctor.map φ).arr = ((β.app a).toFunctor.map φ).arr)
  (hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (M : F.obj a),
    ((α.naturality f).hom.toNatTrans.app M).arr = ((β.naturality f).hom.toNatTrans.app M).arr)

/-- Two strong transformations to the pseudofunctor of `G` are isomorphic if they have the same
underlying sections of `X` on objects and of `R` on morphisms, and their naturality isomorphisms
have the same underlying sections of `R`. The components of the isomorphism are identity arrows. -/
def strongTransIsoMk : α ≅ β :=
  have harr (a : LocallyDiscrete Cᵒᵖ) (M : F.obj a) :=
    toPseudofunctor_eqToHom_arr (G := G) (Fiber.ext (hobj a M))
  StrongTrans.isoMk
    (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun M ↦ eqToIso (Fiber.ext (hobj a M)))
      fun {M N} φ ↦ Fiber.hom_ext <| (toPseudofunctor_comp_arr_of_right _ (harr a N)).trans <|
        (hmap a φ).trans (toPseudofunctor_comp_arr_of_left _ (harr a M)).symm))
    (fun {a b} f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun M ↦ Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_left _ (harr b _)).trans <| (hnat f M).symm.trans
        (toPseudofunctor_comp_arr_of_right _
          (toPseudofunctor_map_map_arr_of_eq f (harr a M))).symm)

/-- The components of the forward morphism of `strongTransIsoMk` are identity arrows. -/
@[simp]
lemma strongTransIsoMk_hom_as_app_toNatTrans_app_arr {a : LocallyDiscrete Cᵒᵖ} (M : F.obj a) :
    (((strongTransIsoMk hobj hmap hnat).hom.as.app a).toNatTrans.app M).arr =
      G.e.app a.as ((α.app a).toFunctor.obj M).as :=
  toPseudofunctor_eqToHom_arr (Fiber.ext (hobj a M))

/-- The components of the inverse of `strongTransIsoMk` are identity arrows. -/
@[simp]
lemma strongTransIsoMk_inv_as_app_toNatTrans_app_arr {a : LocallyDiscrete Cᵒᵖ} (M : F.obj a) :
    (((strongTransIsoMk hobj hmap hnat).inv.as.app a).toNatTrans.app M).arr =
      G.e.app a.as ((β.app a).toFunctor.obj M).as :=
  toPseudofunctor_eqToHom_arr (Fiber.ext (hobj a M)).symm

end StrongTransIsoMk

variable (G) in
/-- The functor from the discrete category on the sections of `X` over `U` to the groupoid of
sections of `G` over `U`, the identity on objects. -/
@[expose] def ofObjectsFunctor (a : LocallyDiscrete Cᵒᵖ) :
    (ofPresheaf.{w'} G.X).obj a ⥤ (toPseudofunctor.{w'} G).obj a where
  obj M := ⟨ofPresheaf.objEquiv a.as M⟩
  map φ := eqToHom (congrArg Fiber.mk (ofPresheaf.eq_of_hom (X := a.as) φ))
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

/-- The functor `ofObjectsFunctor` sends morphisms to identity arrows. -/
@[simp]
lemma ofObjectsFunctor_map_arr {a : LocallyDiscrete Cᵒᵖ} {M N : (ofPresheaf.{w'} G.X).obj a}
    (φ : M ⟶ N) :
    ((ofObjectsFunctor G a).map φ).arr = G.e.app a.as (ofPresheaf.objEquiv a.as M) :=
  toPseudofunctor_eqToHom_arr (congrArg Fiber.mk (ofPresheaf.eq_of_hom (X := a.as) φ))

variable (G) in
/-- The strong transformation from the discrete pseudofunctor of the presheaf of objects `X` to the
pseudofunctor of `G`. It is the identity on objects and sends every morphism to an identity. -/
@[expose] def ofObjects : ofPresheaf.{w'} G.X ⟶ toPseudofunctor.{w'} G :=
  strongTransMk (ofObjectsFunctor G) (fun _ _ _ _ ↦ rfl)
    (fun _ _ f _ _ φ ↦ (ofObjectsFunctor_map_arr _).trans <|
      (NatTrans.naturality_apply G.e f.as _).trans
        (congrArg (G.R.map f.as) (ofObjectsFunctor_map_arr φ).symm))
    (fun _ _ ↦ ofObjectsFunctor_map_arr _) (fun _ _ _ _ _ _ ↦ ofObjectsFunctor_map_arr _)

/-- The naturality isomorphisms of `ofObjects` are identity arrows. -/
lemma ofObjects_naturality_hom_app_arr {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : (ofPresheaf.{w'} G.X).obj a) :
    (((ofObjects G).naturality f).hom.toNatTrans.app x).arr =
      G.e.app b.as (G.X.map f.as (ofPresheaf.objEquiv a.as x)) :=
  strongTransMk_naturality_hom_toNatTrans_app_arr _ _ _ _ _ f x

/-- The naturality isomorphisms of `ofPresheafMap q ≫ ofObjects G` are identity arrows. -/
lemma ofPresheafMap_comp_ofObjects_naturality_hom_app_arr {Q : Cᵒᵖ ⥤ Type w} (q : Q ⟶ G.X)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (r : (ofPresheaf.{w'} Q).obj a) :
    (((ofPresheafMap.{w'} q ≫ ofObjects G).naturality f).hom.toNatTrans.app r).arr =
      G.e.app b.as (q.app b.as (Q.map f.as (ofPresheaf.objEquiv a.as r))) := by
  rw [StrongTrans.comp_naturality_hom_app]
  refine (toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).trans ?_
  refine (ofObjects_naturality_hom_app_arr f _).trans ?_
  exact congrArg (G.e.app b.as) (NatTrans.naturality_apply q f.as _).symm

end TauCeti.CategoryTheory.GroupoidObject
