/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Sections of functors to types

A functor to types with an element over an initial object has a section
(`CategoryTheory.Functor.nonempty_sections_of_isInitial`). For a presheaf of types on `C` this
applies to the initial object `op T` of `Cᵒᵖ` given by a terminal object `T` of `C`.
-/

public section

namespace CategoryTheory.Functor

open Limits

/-- A functor to types with an element over an initial object has a section. -/
lemma nonempty_sections_of_isInitial {C : Type*} [Category* C] (F : C ⥤ Type*) {X : C}
    (hX : IsInitial X) (x : F.obj X) : F.sections.Nonempty :=
  ⟨_, (Types.sectionOfCone (coneOfDiagramInitial hX F) x).property⟩

end CategoryTheory.Functor
