/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.QuiverTotal
public import TauCeti.CategoryTheory.Elements
public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# The action groupoid of a groupoid action

Let a category `C` act on a map `p : X → C` (`TauCeti.GroupoidAction`). The **action groupoid**
`C ⋉ X` (`TauCeti.GroupoidAction.ActionGroupoid`) has the points of `X` as objects, and for every
arrow `a` of `C` and every `x` with `a.left = p x` an arrow `x ⟶ a · x`
(`TauCeti.GroupoidAction.ActionGroupoid.arrow`). It is the category of elements of the functor
`C ⥤ Type` of fibres of `p` (`TauCeti.GroupoidAction.toFunctor`), so its arrows and their
composition are those of `CategoryTheory.Functor.Elements`; this file identifies its objects with
`X` (`TauCeti.GroupoidAction.ActionGroupoid.objEquiv`). It is a groupoid when `C` is one.

The projection `C ⋉ X ⥤ C` is bijective on the arrows out of each object
(`CategoryTheory.Functor.Elements.bijective_star_π`), so the arrows out of `x` are the arrows of `C`
out of `p x` (`TauCeti.GroupoidAction.ActionGroupoid.bijective_arrow`). An equivariant map
`φ : X → Y` induces a functor `C ⋉ X ⥤ C ⋉ Y` over `C`
(`TauCeti.GroupoidAction.ActionGroupoid.map`), which is bijective on the arrows out of each object.

The topology of `C ⋉ X` is in `TauCeti.Topology.CategoryTheory.Elements.Action`, and its structure
of a proper étale Lie groupoid in `TauCeti.Geometry.Manifold.Groupoid.Action.ActionGroupoid`.

## Main definitions

* `TauCeti.GroupoidAction.ActionGroupoid`: the action groupoid `C ⋉ X`.
* `TauCeti.GroupoidAction.ActionGroupoid.objEquiv`: the identification of `X` with the objects.
* `TauCeti.GroupoidAction.ActionGroupoid.arrowHom`: the arrow `x ⟶ a · x` given by an arrow `a`.
* `TauCeti.GroupoidAction.ActionGroupoid.arrow`: the same arrow, as an element of the total quiver.
* `TauCeti.GroupoidAction.ActionGroupoid.map`: the functor induced by an equivariant map.

## Main results

* `TauCeti.GroupoidAction.ActionGroupoid.bijective_arrow`: the arrows out of `x` are the arrows of
  `C` out of `p x`.
* `TauCeti.GroupoidAction.ActionGroupoid.bijective_star_map`: the functors induced by equivariant
  maps are bijective on the arrows out of each object.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.3 (action groupoids of
  groupoid actions).
-/

public section

open CategoryTheory Function

namespace TauCeti

/-! ### Objects and arrows -/

/-- The **action groupoid** `C ⋉ X` of an action of `C` on a map `p : X → C`, as the category of
elements of the functor of fibres of `p`. Its objects are the points of `X`
(`TauCeti.GroupoidAction.ActionGroupoid.objEquiv`), and an arrow `a` of `C` with source `p x` gives
an arrow `x ⟶ a · x` (`TauCeti.GroupoidAction.ActionGroupoid.arrow`). It is a category for every
category `C`, and a groupoid when `C` is one. -/
abbrev GroupoidAction.ActionGroupoid (C : Type*) [Category C] {X : Type*} (p : X → C)
    [GroupoidAction C p] :=
  (toFunctor C p).Elements

namespace GroupoidAction.ActionGroupoid

variable (C : Type*) [Category C] {X : Type*} (p : X → C) [GroupoidAction C p]

/-- The points of `X` are the objects of the action groupoid: the point `x` is the object over
`p x` given by `x` as a point of the fibre. -/
def objEquiv : X ≃ ActionGroupoid C p where
  toFun x := ⟨(⟨x, rfl⟩ : {y : X // p y = p x})⟩
  invFun z := z.val.val
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨x, rfl⟩ := z
    rfl

variable {C p}

/-- The object of `C` underlying the object `x` is the anchor `p x`. -/
@[simp]
theorem obj_objEquiv (x : X) : (objEquiv C p x).obj = p x := (rfl)

/-- The point of the fibre underlying the object `x` is `x`. -/
theorem coe_val_objEquiv (x : X) :
    ((show {y : X // p y = (objEquiv C p x).obj} from (objEquiv C p x).val) : X) = x := (rfl)

/-- The point of `X` underlying an object lies over the underlying object of `C`. -/
theorem anchor_objEquiv_symm (z : ActionGroupoid C p) : p ((objEquiv C p).symm z) = z.obj :=
  z.val.property

/-- The action groupoid of an action of a groupoid is a groupoid. -/
instance [IsGroupoid C] : IsGroupoid (ActionGroupoid C p) :=
  letI := Groupoid.ofIsGroupoid (C := C)
  inferInstance

/-- The target of an arrow is the translate of its source. -/
theorem right_eq_objEquiv_act (a : Quiver.Total (ActionGroupoid C p)) :
    a.right = objEquiv C p (GroupoidAction.act ⟨a.left.obj, a.right.obj, a.hom.hom⟩
      ((objEquiv C p).symm a.left) (anchor_objEquiv_symm _).symm) := by
  rw [← Equiv.symm_apply_eq]
  exact ((GroupoidAction.coe_fiberMap _ _).symm.trans (congrArg Subtype.val a.hom.map_val)).symm

/-- The morphism of the action groupoid from `x` to `a · x` given by an arrow `a` of `C` with
source `p x`. -/
def arrowHom (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    objEquiv C p x ⟶ objEquiv C p (act a x h) :=
  Functor.Elements.homMk (Quiver.homOfEq a.hom (h.trans (obj_objEquiv x).symm)
      ((p_act a x h).symm.trans (obj_objEquiv _).symm)) <|
    Subtype.ext ((coe_fiberMap _ _).trans ((act_congr
      (Quiver.Total.mk_homOfEq a _ _) (coe_val_objEquiv x) _ h).trans (coe_val_objEquiv _).symm))

/-- The arrow of the action groupoid from `x` to `a · x` given by an arrow `a` of `C` with source
`p x`, as an element of the total quiver: the morphism `arrowHom a x h`. -/
def arrow (a : Quiver.Total C) (x : X) (h : a.left = p x) : Quiver.Total (ActionGroupoid C p) :=
  ⟨_, _, arrowHom a x h⟩

/-- The arrow `arrow a x h` of the total quiver is the morphism `arrowHom a x h`. -/
theorem mk_arrowHom (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    (⟨_, _, arrowHom a x h⟩ : Quiver.Total (ActionGroupoid C p)) = arrow a x h := (rfl)

/-- The source of `arrow a x` is the object `x`. -/
@[simp]
theorem arrow_left (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    (arrow a x h).left = objEquiv C p x := (rfl)

/-- The target of `arrow a x` is the object `a · x`. -/
@[simp]
theorem arrow_right (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    (arrow a x h).right = objEquiv C p (act a x h) := (rfl)

/-- The arrow of `C` underlying `arrow a x` is `a`. -/
@[simp]
theorem mk_arrow_hom_hom (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    (⟨(arrow a x h).left.obj, (arrow a x h).right.obj, (arrow a x h).hom.hom⟩ : Quiver.Total C) =
      a :=
  Quiver.Total.mk_homOfEq a _ _

/-- The arrows out of `x` are the arrows of `C` out of `p x`. -/
theorem bijective_arrow (x : X) :
    Bijective fun f : Σ n, (p x ⟶ n) ↦
      (⟨objEquiv C p (act ⟨p x, f.1, f.2⟩ x rfl), arrowHom ⟨p x, f.1, f.2⟩ x rfl⟩ :
        Σ z, (objEquiv C p x ⟶ z)) := by
  refine (Bijective.of_comp_iff'
    (Functor.Elements.bijective_star_π (toFunctor C p) (objEquiv C p x)) _).1 ?_
  -- The composite with the projection is the identity.
  have h (f : Σ n, (p x ⟶ n)) := Quiver.Total.mk_sigma_injective (p x)
    (a₁ := ⟨_, (arrowHom ⟨p x, f.1, f.2⟩ x rfl).hom⟩) (a₂ := f)
    (mk_arrow_hom_hom ⟨p x, f.1, f.2⟩ x rfl)
  exact bijective_iff_has_inverse.2 ⟨id, h, h⟩

section Map

variable {Y : Type*} {q : Y → C} [GroupoidAction C q] {φ : X → Y}

/-- The functor of action groupoids induced by an equivariant map `φ : X → Y`. It sends the object
`x` to `φ x` and lies over the identity of `C`. -/
def map (hφ : GroupoidAction.IsEquivariant p q φ) : ActionGroupoid C p ⥤ ActionGroupoid C q where
  obj z := ⟨hφ.fiberRestrict z.obj z.val⟩
  map {z w} f := Functor.Elements.homMk f.hom <| by
    rw [← show (toFunctor C p).map f.hom z.val = w.val from f.map_val]
    exact (hφ.fiberRestrict_fiberMap f.hom z.val).symm

/-- The functor induced by `φ` sends the object `x` to the object `φ x`. -/
theorem map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    (map hφ).obj z = objEquiv C q (φ ((objEquiv C p).symm z)) := by
  rw [← Equiv.symm_apply_eq]
  exact hφ.coe_fiberRestrict z.obj z.val

/-- The functor induced by `φ` sends the object `x` to the object `φ x`. -/
@[simp]
theorem map_obj_objEquiv (hφ : GroupoidAction.IsEquivariant p q φ) (x : X) :
    (map hφ).obj (objEquiv C p x) = objEquiv C q (φ x) :=
  map_obj hφ _

/-- The point of `Y` under the image of an object `z` is the image under `φ` of the point of `X`
under `z`. -/
@[simp]
theorem objEquiv_symm_map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    (objEquiv C q).symm ((map hφ).obj z) = φ ((objEquiv C p).symm z) :=
  hφ.coe_fiberRestrict z.obj z.val

/-- The functor induced by an equivariant map lies over `C`, on objects and on arrows: composed
with the projection to `C`, it is the projection. -/
@[simp]
theorem map_π (hφ : GroupoidAction.IsEquivariant p q φ) :
    map hφ ⋙ Functor.Elements.π (toFunctor C q) = Functor.Elements.π (toFunctor C p) := (rfl)

/-- The functor induced by an equivariant map lies over `C`. -/
@[simp]
theorem obj_map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    ((map hφ).obj z).obj = z.obj := (rfl)

/-- The functor induced by an equivariant map is bijective on the arrows out of each object, as
both action groupoids have the arrows of `C` there. -/
theorem bijective_star_map (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    Bijective ((map hφ).toPrefunctor.star z) :=
  (Bijective.of_comp_iff' (Functor.Elements.bijective_star_π (toFunctor C q) ((map hφ).obj z)) _).1
    (Functor.Elements.bijective_star_π (toFunctor C p) z)

end Map

end GroupoidAction.ActionGroupoid

end TauCeti
