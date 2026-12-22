/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete.StrongTrans
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Map

/-!
# Cocones under a groupoid object

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`, and
let `H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor. A cocone under `G` with values in `H` is a
strong transformation `h : X ⟶ H` from the discrete pseudofunctor of `X`, with an invertible
modification `β : h ∘ s ≅ h ∘ t` such that `β (c r r') = β r ≫ β r'` for composable arrows `r` and
`r'`. This file shows that a cocone extends to a strong transformation from the pseudofunctor
`U ↦ (X(U), R(U))` of `G` to `H`, and that every such strong transformation restricts to a cocone.
That the two constructions are inverse to each other, as an equivalence of categories, is proved in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Equivalence`.

To keep the computations in the fibres of `H`, a strong transformation `h : P ⟶ H` out of a discrete
pseudofunctor is described by its values `objApp h x` at the sections `x` of `P`, the
identifications `objAppMap h p` of its values at equal sections and its comparisons `objAppIso h f
x` with restriction, and a modification `β : h ∘ s ⟶ h ∘ t` by its components `cellApp β r` at the
sections `r` of `R`. These operations are defined for arbitrary parallel morphisms of presheaves in
`TauCeti.CategoryTheory.Sites.Descent.Discrete.StrongTrans`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.Cocone G H`: cocones under `G` with values in `H`.
* `TauCeti.CategoryTheory.GroupoidObject.arrowIso G`: the tautological invertible modification
  between the two composites `R ⟶ X ⟶ (X, R)`.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.toStrongTrans`: the strong transformation given by a
  cocone.
* `TauCeti.CategoryTheory.GroupoidObject.Cocone.ofStrongTrans`: the cocone given by a strong
  transformation.

## References

* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}

section Cocone

variable (G H) in
/-- A cocone under the groupoid object `G = (X, R, s, t, e, c, i)` with values in a pseudofunctor
`H`: a strong transformation `h : X ⟶ H` and an invertible modification `β : h ∘ s ≅ h ∘ t` with
`β (c r r') = β r ≫ β r'` for every pair of composable arrows (Stacks, Lemma 78.23.2 (044U)). -/
structure Cocone where
  /-- The underlying strong transformation from the presheaf of objects. -/
  hom : ofPresheaf.{w'} G.X ⟶ H
  /-- The invertible modification between its composites with `s` and `t`. -/
  iso : ofPresheafMap.{w'} G.s ≫ hom ≅ ofPresheafMap.{w'} G.t ≫ hom
  /-- The invertible modification sends composites of arrows to composites. -/
  cellApp_c {a : LocallyDiscrete Cᵒᵖ} (r r' : G.R.obj a.as)
    (h : G.t.app a.as r = G.s.app a.as r') :
    arrowApp iso.hom (G.c r r' h) (G.s_c r r' h) (G.t_c r r' h) =
      cellApp iso.hom r ≫ objAppMap hom h ≫ cellApp iso.hom r'

namespace Cocone

variable (c : Cocone.{w'} G H) {a b : LocallyDiscrete Cᵒᵖ}

/-- The morphism of `H` attached by a cocone to a morphism of the groupoid of sections of `G`. -/
def map {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    objApp c.hom x.as ⟶ objApp c.hom y.as :=
  arrowApp c.iso.hom φ.arr φ.s_arr φ.t_arr

/-- The definition of `map`, whose body is not exposed. -/
lemma map_def {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    c.map φ = arrowApp c.iso.hom φ.arr φ.s_arr φ.t_arr := (rfl)

/-- A cocone sends composites of arrows to composites, for arrows between given objects. -/
lemma arrowApp_c {r r' r'' : G.R.obj a.as} {x y z : G.X.obj a.as}
    (hs : G.s.app a.as r = x) (ht : G.t.app a.as r = y) (hs' : G.s.app a.as r' = y)
    (ht' : G.t.app a.as r' = z) (hs'' : G.s.app a.as r'' = x) (ht'' : G.t.app a.as r'' = z)
    (hc : r'' = G.c r r' (ht.trans hs'.symm)) :
    arrowApp c.iso.hom r'' hs'' ht'' =
      arrowApp c.iso.hom r hs ht ≫ arrowApp c.iso.hom r' hs' ht' := by
  subst hc hs ht ht'
  have := c.cellApp_c r r' hs'.symm
  rw [arrowApp_def] at this
  simp [arrowApp_def, this]

/-- Identity arrows are mapped to the identifications of `c.hom` at equal sections. -/
lemma arrowApp_eq_objAppMap {r : G.R.obj a.as} {x y : G.X.obj a.as} (hs : G.s.app a.as r = x)
    (ht : G.t.app a.as r = y) (hr : r = G.e.app a.as x) :
    arrowApp c.iso.hom r hs ht = objAppMap c.hom (by rw [← ht, hr, G.t_e]) := by
  obtain rfl : x = y := by rw [← ht, hr, G.t_e]
  rw [objAppMap_rfl, ← cancel_epi (arrowApp c.iso.hom r hs ht), Category.comp_id]
  exact (c.arrowApp_c _ _ _ _ _ _ (by subst hr; exact (G.e_c' _ _ _).symm)).symm

/-- The morphisms attached to arrows are compatible with composition. -/
lemma map_comp {x y z : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) (ψ : y ⟶ z) :
    c.map (φ ≫ ψ) = c.map φ ≫ c.map ψ :=
  c.arrowApp_c _ _ _ _ _ _ (toPseudofunctor_comp_arr φ ψ)

/-- Identity arrows are mapped to the identifications of `c.hom` at equal sections. -/
lemma map_eq_objAppMap {x y : (toPseudofunctor.{w'} G).obj a} {φ : x ⟶ y}
    (hφ : φ.arr = G.e.app a.as x.as) : c.map φ = objAppMap c.hom (as_eq_of_arr_eq hφ) :=
  c.arrowApp_eq_objAppMap _ _ hφ

/-- The component over `a` of the strong transformation of a cocone. -/
@[expose] def functor (a : LocallyDiscrete Cᵒᵖ) : (toPseudofunctor.{w'} G).obj a ⥤ H.obj a where
  obj x := objApp c.hom x.as
  map φ := c.map φ
  map_id x := (c.map_eq_objAppMap (toPseudofunctor_id_arr x)).trans (objAppMap_rfl _ _)
  map_comp φ ψ := c.map_comp φ ψ

/-- The morphisms attached to arrows are compatible with restriction. -/
lemma map_map (f : a ⟶ b) {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    c.map (((toPseudofunctor.{w'} G).map f).toFunctor.map φ) ≫
        objAppMap c.hom (toPseudofunctor_map_obj_as f y) ≫ (objAppIso c.hom f y.as).hom =
      (objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom) ≫
        (H.map f).toFunctor.map (c.map φ) := by
  rw [map_def, map_def, Category.assoc, ← arrowApp_map c.iso.hom f φ.arr φ.s_arr φ.t_arr,
    arrowApp_comp_objAppMap_assoc, objAppMap_comp_arrowApp_assoc]
  exact congrArg (· ≫ _) (arrowApp_congr c.iso.hom (toPseudofunctor_map_map_arr f φ) _ _)

/-- The naturality isomorphisms of the strong transformation of a cocone.

The body is exposed because the coherence fields of the exposed `toStrongTrans` are proved by
`functorNatIso_id` and `functorNatIso_comp`, which state its components by definition. -/
@[expose] def functorNatIso (f : a ⟶ b) :
    ((toPseudofunctor.{w'} G).map f).toFunctor ⋙ c.functor b ≅
      c.functor a ⋙ (H.map f).toFunctor :=
  NatIso.ofComponents
    (fun x ↦ objAppMapIso c.hom (toPseudofunctor_map_obj_as f x) ≪≫ objAppIso c.hom f x.as)
    (fun {_ _} φ ↦ c.map_map f φ)

/-- The unit coherence of the strong transformation of a cocone. -/
lemma functorNatIso_id (x : (toPseudofunctor.{w'} G).obj a) :
    (objAppMap c.hom (toPseudofunctor_map_obj_as (𝟙 a) x) ≫ (objAppIso c.hom (𝟙 a) x.as).hom) ≫
      (H.mapId a).hom.toNatTrans.app (objApp c.hom x.as) =
    c.map (((toPseudofunctor.{w'} G).mapId a).hom.toNatTrans.app x) := by
  rw [c.map_eq_objAppMap (toPseudofunctor_mapId_hom_app_arr x), Category.assoc,
    objAppIso_id_hom_comp_mapId, objAppMap_trans]
  exact congrArg (fun k ↦ k x.as) (G.X.map_id a.as)

/-- The composition coherence of the strong transformation of a cocone. -/
lemma functorNatIso_comp {d : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ d)
    (x : (toPseudofunctor.{w'} G).obj a) :
    (objAppMap c.hom (toPseudofunctor_map_obj_as (f ≫ g) x) ≫
        (objAppIso c.hom (f ≫ g) x.as).hom) ≫
          (H.mapComp f g).hom.toNatTrans.app (objApp c.hom x.as) =
      c.map (((toPseudofunctor.{w'} G).mapComp f g).hom.toNatTrans.app x) ≫
        (objAppMap c.hom (toPseudofunctor_map_obj_as g _) ≫ (objAppIso c.hom g _).hom) ≫
          (H.map g).toFunctor.map
            (objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom) := by
  have p : G.X.map (f ≫ g).as x.as = G.X.map g.as (G.X.map f.as x.as) :=
    congrArg (fun k ↦ k x.as) (G.X.map_comp f.as g.as)
  rw [c.map_eq_objAppMap (toPseudofunctor_mapComp_hom_app_arr f g x), Category.assoc,
    objAppIso_comp_hom_comp_mapComp _ _ _ _ p, (H.map g).toFunctor.map_comp, Category.assoc,
    ← objAppMap_comp_objAppIso_hom_assoc, objAppMap_trans_assoc, objAppMap_trans_assoc,
    objAppMap_trans_assoc]

/-- The strong transformation from the pseudofunctor of `G` given by a cocone `(h, β)`: it sends an
object `x` to `h x` and an arrow `r` to `β r`. -/
@[expose] def toStrongTrans : toPseudofunctor.{w'} G ⟶ H where
  app a := (c.functor a).toCatHom
  naturality f := Cat.Hom.isoMk (c.functorNatIso f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete (toPseudofunctor.{w'} G) H
    (fun _ ↦ (c.functor _).toCatHom) (fun f ↦ Cat.Hom.isoMk (c.functorNatIso f)) η
  naturality_id _ :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      fun x ↦ c.functorNatIso_id x
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      fun x ↦ c.functorNatIso_comp f g x

/-- The components of `toStrongTrans` on objects. -/
@[simp]
lemma toStrongTrans_app_toFunctor_obj (x : (toPseudofunctor.{w'} G).obj a) :
    (c.toStrongTrans.app a).toFunctor.obj x = objApp c.hom x.as :=
  (rfl)

/-- The components of `toStrongTrans` on morphisms. -/
@[simp]
lemma toStrongTrans_app_toFunctor_map {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    (c.toStrongTrans.app a).toFunctor.map φ = c.map φ :=
  (rfl)

/-- The naturality isomorphisms of `toStrongTrans`. -/
lemma toStrongTrans_naturality_hom_app (f : a ⟶ b) (x : (toPseudofunctor.{w'} G).obj a) :
    (c.toStrongTrans.naturality f).hom.toNatTrans.app x =
      objAppMap c.hom (toPseudofunctor_map_obj_as f x) ≫ (objAppIso c.hom f x.as).hom :=
  (rfl)

end Cocone

end Cocone

section ArrowIso

variable {a : LocallyDiscrete Cᵒᵖ}

/-- An arrow `r`, as an isomorphism in the groupoid of sections. -/
def arrowObjIso (r : G.R.obj a.as) :
    (⟨G.s.app a.as r⟩ : (toPseudofunctor.{w'} G).obj a) ≅ ⟨G.t.app a.as r⟩ where
  hom := ⟨r, rfl, rfl⟩
  inv := inv ⟨r, rfl, rfl⟩

/-- The underlying arrow of `arrowObjIso r` is `r`. -/
@[simp]
lemma arrowObjIso_hom_arr (r : G.R.obj a.as) : (arrowObjIso.{w'} r).hom.arr = r :=
  (rfl)

variable (G) in
/-- The component over `a` of the tautological arrow `arrowIso`. -/
def arrowNatIso (a : LocallyDiscrete Cᵒᵖ) :
    ((ofPresheafMap.{w'} G.s ≫ ofObjects G).app a).toFunctor ≅
      ((ofPresheafMap.{w'} G.t ≫ ofObjects G).app a).toFunctor :=
  -- Both composites are the arrow `r` composed with the identity arrow which is the image of a
  -- morphism of the discrete fibre (`ofObjectsFunctor_map_arr`), and such a morphism relates equal
  -- sections (`ofPresheaf.eq_of_hom`).
  NatIso.ofComponents (fun r ↦ arrowObjIso (ofPresheaf.objEquiv a.as r)) (fun {_ _} φ ↦
    Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_left (arrowObjIso _).hom (ofObjectsFunctor_map_arr
        (((ofPresheafMap.{w'} G.s).app a).toFunctor.map φ))).trans <|
        (ofPresheaf.eq_of_hom (X := a.as) φ).symm.trans
          (toPseudofunctor_comp_arr_of_right (arrowObjIso _).hom (ofObjectsFunctor_map_arr
            (((ofPresheafMap.{w'} G.t).app a).toFunctor.map φ))).symm)

variable (G) in
/-- The tautological arrow: the invertible modification from `ofObjects ∘ s` to `ofObjects ∘ t`
whose component at a section `r` of `R` is the arrow `r` itself. -/
def arrowIso :
    ofPresheafMap.{w'} G.s ≫ ofObjects G ≅ ofPresheafMap.{w'} G.t ≫ ofObjects G :=
  -- The naturality isomorphisms of `ofPresheafMap G.s ≫ ofObjects G` and
  -- `ofPresheafMap G.t ≫ ofObjects G` are identity arrows
  -- (`ofPresheafMap_comp_ofObjects_naturality_hom_app_arr`), which are absorbed, so both sides
  -- are the restriction of the arrow `r` (`toPseudofunctor_map_map_arr`).
  StrongTrans.isoMk (fun a ↦ Cat.Hom.isoMk (arrowNatIso G a))
    (fun f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun r ↦ Fiber.hom_ext <|
      (toPseudofunctor_comp_arr_of_right _
        (ofPresheafMap_comp_ofObjects_naturality_hom_app_arr G.t f r)).trans <| Eq.symm <|
      (toPseudofunctor_comp_arr_of_left _
        (ofPresheafMap_comp_ofObjects_naturality_hom_app_arr G.s f r)).trans <|
          toPseudofunctor_map_map_arr f (arrowObjIso (ofPresheaf.objEquiv _ r)).hom)

/-- The component of the tautological arrow `arrowIso G` at a section `r` of `R` is the arrow
`r`. -/
@[simp]
lemma cellApp_arrowIso_hom (r : G.R.obj a.as) :
    cellApp (arrowIso.{w'} G).hom r = (arrowObjIso r).hom :=
  cellApp_def _ r

end ArrowIso

namespace Cocone

variable {a b : LocallyDiscrete Cᵒᵖ} (ψ : toPseudofunctor.{w'} G ⟶ H)

/-- The identification of the two composites `R ⟶ X ⟶ H` induced by `arrowIso`. -/
def whiskerArrowIso :
    ofPresheafMap.{w'} G.s ≫ ofObjects G ≫ ψ ≅ ofPresheafMap.{w'} G.t ≫ ofObjects G ≫ ψ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (arrowIso G) ψ ≪≫ α_ _ _ _

/-- The definition of `whiskerArrowIso`, whose body is not exposed. -/
lemma whiskerArrowIso_def :
    whiskerArrowIso ψ = (α_ _ _ _).symm ≪≫ whiskerRightIso (arrowIso G) ψ ≪≫ α_ _ _ _ :=
  (rfl)

/-- The components of `whiskerArrowIso ψ` are the images under `ψ` of the arrows. -/
lemma cellApp_whiskerArrowIso_hom (r : G.R.obj a.as) :
    cellApp (whiskerArrowIso ψ).hom r = (ψ.app a).toFunctor.map (arrowObjIso r).hom := by
  have h : (whiskerArrowIso ψ).hom.as.app a = (arrowIso G).hom.as.app a ▷ ψ.app a := by
    simp only [whiskerArrowIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      StrongTrans.homCategory_comp_as_app, StrongTrans.associator_hom_as_app,
      StrongTrans.associator_inv_as_app, StrongTrans.whiskerRight_as_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact (cellApp_def _ r).trans
    (congrArg (fun t ↦ t.toNatTrans.app ((ofPresheaf.objEquiv a.as).symm r)) h)

/-- The morphism attached to an arrow by `whiskerArrowIso ψ` is its image under `ψ`. -/
lemma arrowApp_whiskerArrowIso_hom {x y : (toPseudofunctor.{w'} G).obj a} (φ : x ⟶ y) :
    arrowApp (whiskerArrowIso ψ).hom φ.arr φ.s_arr φ.t_arr = (ψ.app a).toFunctor.map φ := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨r, hs, ht⟩ := φ
  dsimp only at hs ht
  subst hs ht
  exact (arrowApp_rfl _ _).trans (cellApp_whiskerArrowIso_hom ψ r)

/-- The cocone given by a strong transformation from the pseudofunctor of `G`: its restriction to
the objects and its values on arrows.

The body is exposed because the statement of `ofStrongTrans_iso` uses that the underlying strong
transformation is, by definition, `ofObjects G ≫ ψ`. -/
@[expose] def ofStrongTrans : Cocone G H where
  hom := ofObjects G ≫ ψ
  iso := whiskerArrowIso ψ
  cellApp_c {a} r r' h := by
    let φ' : (⟨G.t.app a.as r⟩ : (toPseudofunctor.{w'} G).obj a) ⟶ ⟨G.t.app a.as r'⟩ :=
      ⟨r', h.symm, rfl⟩
    refine (arrowApp_whiskerArrowIso_hom ψ ((arrowObjIso r).hom ≫ φ')).trans ?_
    refine ((ψ.app a).toFunctor.map_comp _ _).trans ?_
    refine congrArg₂ (· ≫ ·) (cellApp_whiskerArrowIso_hom ψ r).symm
      ((arrowApp_whiskerArrowIso_hom ψ φ').symm.trans ?_)
    simp [arrowApp_def, φ']

/-- The underlying strong transformation of `ofStrongTrans ψ` is the restriction of `ψ` to the
objects. -/
@[simp]
lemma ofStrongTrans_hom : (ofStrongTrans ψ).hom = ofObjects G ≫ ψ :=
  (rfl)

/-- The invertible modification of `ofStrongTrans ψ` is `whiskerArrowIso ψ`. -/
@[simp]
lemma ofStrongTrans_iso : (ofStrongTrans ψ).iso = whiskerArrowIso ψ :=
  (rfl)

end Cocone

end TauCeti.CategoryTheory.GroupoidObject
