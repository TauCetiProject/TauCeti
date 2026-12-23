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

/-- A square from the identity on the image of an object is determined freely
by its left component. The right component is forced by commutativity. -/
theorem fst_map_bijective_of_id (F : A ⥤ B) (X : A) (Y : Comma F (𝟭 B)) :
    Function.Bijective ((fst F (𝟭 B)).map (X := ⟨X, F.obj X, 𝟙 _⟩) (Y := Y)) := by
  have hw (f : (⟨X, F.obj X, 𝟙 _⟩ : Comma F (𝟭 B)) ⟶ Y) :
      F.map f.left ≫ Y.hom = f.right := by
    simp
  refine ⟨fun f g he ↦ hom_ext f g he ?_, fun f ↦ ⟨⟨f, F.map f ≫ Y.hom, by simp⟩, rfl⟩⟩
  exact (hw f).symm.trans ((congrArg (fun k ↦ F.map k ≫ Y.hom) he).trans (hw g))

end CategoryTheory.Comma
