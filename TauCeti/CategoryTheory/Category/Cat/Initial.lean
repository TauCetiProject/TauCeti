/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat.Terminal

/-!
# Initial objects of `Cat`

Every initial object of `Cat` has an empty underlying type.
-/

public section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Cat

/-- Every initial object of `Cat` has an empty underlying type. -/
theorem isEmpty_of_isInitial {C : Cat.{v, u}} (h : IsInitial C) : IsEmpty C := by
  let _ : IsEmpty (Cat.of (ShrinkHoms.{u} (Discrete (ULift.{u} PEmpty)))) := by
    -- `ShrinkHoms` changes only the hom types, not this discrete object type.
    change IsEmpty (Discrete (ULift.{u} PEmpty))
    infer_instance
  let F := IsInitial.to h (Cat.of (ShrinkHoms.{u} (Discrete (ULift.{u} PEmpty))))
  exact Function.isEmpty F.toFunctor.obj

end CategoryTheory.Cat
