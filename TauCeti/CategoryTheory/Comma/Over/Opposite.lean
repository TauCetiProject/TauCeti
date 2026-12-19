/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Morphisms under an object in opposite-valued functors

An opposite-valued functor `D : I ⥤ Cᵒᵖ` reverses the compatibility triangle of a morphism
under an object. This is the compatibility needed to pull morphisms back along the right side of
the square when diagrams on `Under i` are reindexed along
`(Over.opEquivOpUnder i).symm.rightOp : Under i ≌ (Over (op i))ᵒᵖ`.

## Main declarations

* `CategoryTheory.Functor.map_under_w_unop`: the compatibility of a morphism under an object,
  after an opposite-valued functor and `unop`.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Opposite

/-- An opposite-valued functor reverses the compatibility of a morphism under an object. -/
@[reassoc (attr := simp)]
lemma map_under_w_unop {I C : Type*} [Category* I] [Category* C] (D : I ⥤ Cᵒᵖ)
    {i : I} {a b : Under i} (f : a ⟶ b) :
    (D.map f.right).unop ≫ (D.map a.hom).unop = (D.map b.hom).unop :=
  congrArg Quiver.Hom.unop ((D.map_comp a.hom f.right).symm.trans (congrArg D.map (Under.w f)))

end CategoryTheory.Functor
