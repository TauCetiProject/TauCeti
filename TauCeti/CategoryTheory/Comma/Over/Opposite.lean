/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Under-objects as opposite over-objects

Reversing structure arrows identifies `Under i` with the opposite of `Over (op i)`. The
construction takes `Under i` to its double opposite and then applies the opposite of the
inverse of Mathlib's `Over.opEquivOpUnder i : Over (op i) ≌ (Under i)ᵒᵖ`. It is stated with
`Under i` itself as the source so that it can reindex diagrams on `Under i`.

## Main declarations

* `TauCeti.underEquivOpOverOp`: the equivalence `Under i ≌ (Over (op i))ᵒᵖ`.
* `CategoryTheory.Functor.map_under_w_unop`: the compatibility of a morphism under an object,
  after an opposite-valued functor and `unop`.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory Opposite

variable {I : Type*} [Category* I]

/-- Reverse the structure arrows of the category under an object. -/
def underEquivOpOverOp (i : I) : Under i ≌ (Over (op i))ᵒᵖ :=
  (opOpEquivalence (Under i)).symm.trans (Over.opEquivOpUnder i).symm.op

/-- The structure map of the corresponding over-object is the opposite arrow. -/
@[simp]
lemma underEquivOpOverOp_functor_obj_unop_hom (i : I) (a : Under i) :
    (((underEquivOpOverOp i).functor.obj a).unop).hom = a.hom.op := rfl

/-- The corresponding over-object has the opposite of the target as its left object. -/
@[simp]
lemma underEquivOpOverOp_functor_obj_unop_left (i : I) (a : Under i) :
    (((underEquivOpOverOp i).functor.obj a).unop).left = op a.right := rfl

/-- The corresponding map of over-objects reverses the right component. -/
@[simp]
lemma underEquivOpOverOp_functor_map_unop_left (i : I) {a b : Under i} (f : a ⟶ b) :
    (((underEquivOpOverOp i).functor.map f).unop).left = f.right.op := rfl

/-- The structure map of the corresponding under-object is the opposite arrow. -/
@[simp]
lemma underEquivOpOverOp_inverse_obj_hom (i : I) (a : (Over (op i))ᵒᵖ) :
    ((underEquivOpOverOp i).inverse.obj a).hom = a.unop.hom.unop := rfl

/-- The corresponding under-object has the unopposed left object as its right object. -/
@[simp]
lemma underEquivOpOverOp_inverse_obj_right (i : I) (a : (Over (op i))ᵒᵖ) :
    ((underEquivOpOverOp i).inverse.obj a).right = a.unop.left.unop := rfl

/-- The corresponding map of under-objects reverses the left component. -/
@[simp]
lemma underEquivOpOverOp_inverse_map_right (i : I) {a b : (Over (op i))ᵒᵖ} (f : a ⟶ b) :
    ((underEquivOpOverOp i).inverse.map f).right = f.unop.left.unop := rfl

end TauCeti

namespace CategoryTheory.Functor

open Opposite

/-- An opposite-valued functor reverses the compatibility of a morphism under an object. -/
@[reassoc (attr := simp)]
lemma map_under_w_unop {I C : Type*} [Category* I] [Category* C] (D : I ⥤ Cᵒᵖ)
    {i : I} {a b : Under i} (f : a ⟶ b) :
    (D.map f.right).unop ≫ (D.map a.hom).unop = (D.map b.hom).unop :=
  congrArg Quiver.Hom.unop ((D.map_comp a.hom f.right).symm.trans (congrArg D.map (Under.w f)))

end CategoryTheory.Functor
