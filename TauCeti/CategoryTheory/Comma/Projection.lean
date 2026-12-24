/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Projection of morphisms with an initial or terminal component

When the left component of the domain and its image are initial, the right
component alone determines a square. Dually, one can project to the left when
the right component of the codomain and its image are terminal.
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R}

/-- A morphism out of a comma object with initial left component is determined
freely by its right component if the image of the left component is initial. -/
@[to_dual (reorder := X Y) fst_map_bijective_of_isTerminal
/-- A morphism into a comma object with terminal right component is determined
freely by its left component if the image of the right component is terminal. -/]
theorem snd_map_bijective_of_isInitial (h : IsInitial X.left) (hl : IsInitial (L.obj X.left)) :
    Function.Bijective ((snd L R).map (X := X) (Y := Y)) :=
  ⟨fun f g he ↦ hom_ext f g (h.hom_ext _ _) he,
    fun f ↦ ⟨⟨h.to _, f, hl.hom_ext _ _⟩, rfl⟩⟩

end CategoryTheory.Comma
