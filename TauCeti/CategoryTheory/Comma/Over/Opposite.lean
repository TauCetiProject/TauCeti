/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# Under-objects as opposite over-objects

Reversing structure arrows identifies `Under i` with the opposite of `Over (op i)`. This is
Mathlib's `Over.opEquivOpUnder` composed with the double-opposite equivalence, stated with
`Under i` itself as the source so that it can reindex diagrams on `Under i`.

## Main declarations

* `CategoryTheory.Under.equivOpOverOp`: the equivalence `Under i ≌ (Over (op i))ᵒᵖ`.
* `CategoryTheory.Functor.map_under_w_unop`: the compatibility of a morphism under an object,
  after an opposite-valued functor and `unop`.
-/

@[expose] public section

namespace CategoryTheory.Under

open Opposite

variable {I : Type*} [Category* I]

/-- Reverse the structure arrows of the category under an object. -/
def equivOpOverOp (i : I) : Under i ≌ (Over (op i))ᵒᵖ :=
  (opOpEquivalence (Under i)).symm.trans (Over.opEquivOpUnder i).symm.op

/-- The structure map of the corresponding over-object is the opposite arrow. -/
@[simp]
lemma equivOpOverOp_functor_obj_unop_hom (i : I) (a : Under i) :
    (((equivOpOverOp i).functor.obj a).unop).hom = a.hom.op := rfl

/-- The corresponding map of over-objects reverses the right component. -/
@[simp]
lemma equivOpOverOp_functor_map_unop_left (i : I) {a b : Under i} (f : a ⟶ b) :
    (((equivOpOverOp i).functor.map f).unop).left = f.right.op := rfl

end CategoryTheory.Under

namespace CategoryTheory.Functor

open Opposite

/-- An opposite-valued functor reverses the compatibility of a morphism under an object. -/
lemma map_under_w_unop {I C : Type*} [Category* I] [Category* C] (D : I ⥤ Cᵒᵖ)
    {i : I} {a b : Under i} (f : a ⟶ b) :
    (D.map f.right).unop ≫ (D.map a.hom).unop = (D.map b.hom).unop :=
  congrArg Quiver.Hom.unop ((D.map_comp a.hom f.right).symm.trans (congrArg D.map (Under.w f)))

end CategoryTheory.Functor
