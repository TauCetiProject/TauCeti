/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Submonoid.Center
public import Mathlib.CategoryTheory.Profunctor.Basic

/-!
# Centers and endomorphisms of identity profunctors

The endomorphism monoid of the identity profunctor is the categorical center. On a one-object
category this identifies it with the center of the underlying monoid.
-/

public section

universe v u

namespace TauCeti.CategoryTheory.Profunctor

open _root_.CategoryTheory Opposite

/-- The monoid of endomorphisms of `Profunctor.id (C := C)` is isomorphic to the center
`CatCenter C` of `C`. -/
noncomputable def idEndMulEquiv (C : Type u) [Category.{v} C] :
    End (_root_.CategoryTheory.Profunctor.id (C := C)) ≃* CatCenter C :=
  ((Yoneda.fullyFaithful.whiskeringRight C).mulEquivEnd (𝟭 C)).symm

@[simp]
lemma idEndMulEquiv_apply_app {C : Type u} [Category.{v} C]
    (α : End (_root_.CategoryTheory.Profunctor.id (C := C))) (X : C) :
    (idEndMulEquiv C α).app X = (α.asHom.app X).app (op X) (𝟙 X) := by
  -- `mulEquivEnd` uses the Yoneda preimage, which evaluates at the identity morphism.
  dsimp only [idEndMulEquiv, CatCenter.app]
  rfl

@[simp]
lemma idEndMulEquiv_symm_apply_asHom_app_app_apply {C : Type u} [Category.{v} C]
    (z : CatCenter C) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    (((idEndMulEquiv C).symm z).asHom.app X).app Y f = f ≫ z.app X := by
  -- The inverse is whiskering with Yoneda: a component acts by postcomposition with `z`.
  dsimp only [idEndMulEquiv]
  rfl

/-- For a monoid `M`, the endomorphisms of `Profunctor.id` on `SingleObj M` are isomorphic as a
monoid to the center `Submonoid.center M`. -/
noncomputable def singleObjIdEndMulEquiv (M : Type u) [Monoid M] :
    End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M)) ≃* Submonoid.center M :=
  (idEndMulEquiv (SingleObj M)).trans
    { toFun := fun z ↦ ⟨z.app (SingleObj.star M), Submonoid.mem_center_iff.mpr fun g ↦ by
        have h : (g : SingleObj.star M ⟶ SingleObj.star M) ≫ z.app (SingleObj.star M) =
            z.app (SingleObj.star M) ≫ g := z.naturality g
        simpa [SingleObj.comp_as_mul] using h.symm⟩
      invFun := fun z ↦ End.of (SingleObj.natTrans z.val fun g ↦ by
        have h : g * z.val = z.val * g := Submonoid.mem_center_iff.mp z.property g
        simpa [SingleObj.comp_as_mul] using h.symm)
      left_inv := fun z ↦ by
        ext ⟨⟩
        -- `SingleObj.natTrans` recovers its sole component by evaluation at `star`.
        rfl
      right_inv := fun z ↦ by
        ext
        -- Evaluating `SingleObj.natTrans` at `star` returns the original central element.
        rfl
      map_mul' := fun x y ↦ by
        ext
        -- Multiplication in the categorical center is pointwise, so evaluate it at `star`.
        rfl }

@[simp]
lemma singleObjIdEndMulEquiv_apply_coe {M : Type u} [Monoid M]
    (α : End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M))) :
    (singleObjIdEndMulEquiv M α : M) = (α.asHom.app (SingleObj.star M)).app (op (SingleObj.star M))
      (𝟙 (SingleObj.star M)) := by
  dsimp only [singleObjIdEndMulEquiv]
  exact idEndMulEquiv_apply_app α (SingleObj.star M)

@[simp]
lemma singleObjIdEndMulEquiv_symm_apply_asHom_app_app_apply {M : Type u} [Monoid M]
    (z : Submonoid.center M) (X : SingleObj M) (Y : (SingleObj M)ᵒᵖ) (f : Y.unop ⟶ X) :
    (((singleObjIdEndMulEquiv M).symm z).asHom.app X).app Y f = (z : M) * f := by
  dsimp only [singleObjIdEndMulEquiv]
  exact idEndMulEquiv_symm_apply_asHom_app_app_apply _ X Y f

/-- Whenever the center of a monoid `M` is nontrivial, the globular endomorphisms of
`Profunctor.id (C := SingleObj M)` do not form a subsingleton. -/
theorem not_subsingleton_id_hom_singleObj_of_nontrivial_center (M : Type u) [Monoid M]
    [Nontrivial (Submonoid.center M)] :
    ¬ Subsingleton (_root_.CategoryTheory.Profunctor.id (C := SingleObj M) ⟶
      _root_.CategoryTheory.Profunctor.id) := by
  intro h
  have : Subsingleton (End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M))) :=
    ⟨fun α β ↦ End.ext (Subsingleton.elim α.asHom β.asHom)⟩
  have hsub : Subsingleton (Submonoid.center M) :=
    (singleObjIdEndMulEquiv M).symm.injective.subsingleton
  exact not_subsingleton (Submonoid.center M) hsub

end TauCeti.CategoryTheory.Profunctor
