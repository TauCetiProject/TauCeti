/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.End

/-!
# Pointwise evaluation of chosen coend maps in types

This evaluation rule supports computations on coend generators after the functorial maps have
been rewritten to `chosenCoend.map`.
-/

public section

open Opposite

namespace CategoryTheory.Limits

universe w v u

/-- A map of chosen coends in types acts on a generator by the corresponding component. -/
@[simp]
lemma chosenCoend.ι_map_apply {J : Type u} [Category.{v} J]
    {F G : Jᵒᵖ ⥤ J ⥤ Type w} [ChosenCoendsOfShape J (Type w)]
    (f : F ⟶ G) (j : J) (x : (F.obj (op j)).obj j) :
    chosenCoend.map f (chosenCoend.ι F j x) =
      chosenCoend.ι G j ((f.app (op j)).app j x) :=
  ConcreteCategory.congr_hom (chosenCoend.ι_map f j) x

end CategoryTheory.Limits
