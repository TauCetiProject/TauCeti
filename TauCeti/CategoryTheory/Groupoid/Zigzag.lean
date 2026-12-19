/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid

/-!
# Zigzags in a groupoid

In a groupoid every morphism can be reversed, so two objects are connected by a zigzag of
morphisms exactly when there is a morphism between them. Hence the connected components of a
groupoid are its isomorphism classes.

## Main results

* `CategoryTheory.zigzag_iff_nonempty_hom`: in a groupoid, two objects are related by `Zigzag`
  exactly when there is a morphism from one to the other.
-/

public section

universe v u

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [IsGroupoid D]

/-- In a groupoid, two objects are related by a zigzag of morphisms exactly when there is a
morphism from the first to the second. -/
theorem zigzag_iff_nonempty_hom {x y : D} : Zigzag x y ↔ Nonempty (x ⟶ y) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ Zigzag.of_hom f⟩
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | tail _ hyz ih =>
    obtain ⟨f⟩ := ih
    rcases hyz with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    exacts [⟨f ≫ g⟩, ⟨f ≫ inv g⟩]

end CategoryTheory
