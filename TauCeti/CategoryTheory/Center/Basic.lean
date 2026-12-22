/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Submonoid.Center

/-!
# Components of central elements

An element `z` of the centre `CatCenter C` is a natural endomorphism of the identity functor, so
conjugating its component at `X` by an isomorphism `e : X ≅ Y` gives its component at `Y`
(`CategoryTheory.CatCenter.inv_comp_app_comp_hom`). For a thin category `D` and a monoid `G`, an
element of the centre of `D × SingleObj G` is determined by its group components
(`CategoryTheory.CatCenter.ext_prod_singleObj`). On a one-object category `SingleObj M`,
`CategoryTheory.CatCenter.singleObjMulEquiv` identifies `CatCenter (SingleObj M)` with
`Submonoid.center M`. The equivalence `CategoryTheory.CatCenter.uliftMulEquiv` transports
central endomorphisms across a lift of the object universe.
-/

public section

universe w v u

namespace CategoryTheory.CatCenter

variable {C : Type u} [Category.{v} C]

/-- Conjugating the component of a central element by an isomorphism gives its component at the
target. -/
lemma inv_comp_app_comp_hom (z : CatCenter C) {X Y : C} (e : X ≅ Y) :
    e.inv ≫ z.app X ≫ e.hom = z.app Y := by
  rw [← z.naturality, e.inv_hom_id_assoc]

/-- A central endomorphism of `D × SingleObj G`, for a thin category `D` (such as `Discrete I` or
`Codiscrete I`), is determined by its group components. -/
theorem ext_prod_singleObj {D : Type*} [Category* D] [Quiver.IsThin D] {G : Type*} [Monoid G]
    {z w : CatCenter (D × SingleObj G)}
    (h : ∀ x : D × SingleObj G, (z.app x).2 = (w.app x).2) : z = w :=
  CatCenter.ext _ _ fun x ↦ Prod.hom_ext (Subsingleton.elim _ _) (h x)

section ULift

attribute [local instance] uliftCategory

/-- Lifting the objects of a category leaves its categorical center unchanged. -/
def uliftMulEquiv (C : Type u) [Category.{v} C] : CatCenter (ULift.{w} C) ≃* CatCenter C where
  toFun z := ⟨{
    app X := z.app (ULift.up X)
    naturality _ _ f := z.naturality f }⟩
  invFun z := ⟨{
    app X := z.app X.down
    naturality _ _ f := z.naturality f }⟩
  left_inv z := by
    ext X
    rfl
  right_inv z := by
    ext X
    rfl
  map_mul' z w := by
    ext X
    rfl

@[simp]
lemma uliftMulEquiv_apply_app (C : Type u) [Category.{v} C]
    (z : CatCenter (ULift.{w} C)) (X : C) :
    (uliftMulEquiv C z).app X = z.app (ULift.up X) := (rfl)

@[simp]
lemma uliftMulEquiv_symm_apply_app (C : Type u) [Category.{v} C]
    (z : CatCenter C) (X : ULift.{w} C) :
    ((uliftMulEquiv C).symm z).app X = z.app X.down := (rfl)

end ULift

/-- For a monoid `M`, the categorical center of `SingleObj M` is isomorphic as a monoid to
`Submonoid.center M`. -/
def singleObjMulEquiv (M : Type*) [Monoid M] :
    CatCenter (SingleObj M) ≃* Submonoid.center M where
  toFun z := ⟨z.app (SingleObj.star M), Submonoid.mem_center_iff.mpr fun g ↦ by
    have h : (g : SingleObj.star M ⟶ SingleObj.star M) ≫ z.app (SingleObj.star M) =
        z.app (SingleObj.star M) ≫ g := z.naturality g
    simpa [SingleObj.comp_as_mul] using h.symm⟩
  invFun z := End.of (SingleObj.natTrans z.val fun g ↦ by
    have h : g * z.val = z.val * g := Submonoid.mem_center_iff.mp z.property g
    simpa [SingleObj.comp_as_mul] using h.symm)
  left_inv z := by
    ext ⟨⟩
    -- `SingleObj.natTrans` recovers its sole component by evaluation at `star`.
    rfl
  right_inv z := by
    ext
    -- Evaluating `SingleObj.natTrans` at `star` returns the original central element.
    rfl
  map_mul' x y := by
    ext
    simp [CatCenter.mul_app', SingleObj.comp_as_mul]

@[simp]
lemma singleObjMulEquiv_apply_coe {M : Type*} [Monoid M] (z : CatCenter (SingleObj M)) :
    (singleObjMulEquiv M z : M) = z.app (SingleObj.star M) := by
  dsimp only [singleObjMulEquiv]
  rfl

@[simp]
lemma singleObjMulEquiv_symm_apply_app {M : Type*} [Monoid M]
    (z : Submonoid.center M) (X : SingleObj M) :
    ((singleObjMulEquiv M).symm z).app X = (z : M) := by
  dsimp only [singleObjMulEquiv]
  rfl

end CategoryTheory.CatCenter
