/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.IsConnected
import TauCeti.CategoryTheory.Groupoid.ConnectedComponents

/-!
# Arrows of the free groupoid on a category

Let `C` be a category and `C[C⁻¹]` the free groupoid on it, Mathlib's `CategoryTheory.FreeGroupoid`.

There is an arrow of `C[C⁻¹]` between two objects of `C` exactly when they are joined by a zigzag
of arrows of `C` (`CategoryTheory.FreeGroupoid.nonempty_hom_iff_zigzag`).
-/

public section

universe v u

namespace CategoryTheory.FreeGroupoid

variable {C : Type u} [Category.{v} C]

/-- Two objects of `C` are joined by an arrow of the free groupoid exactly when they are joined by a
zigzag of arrows of `C`. -/
theorem nonempty_hom_iff_zigzag {X Y : C} :
    Nonempty (FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y) ↔ Zigzag X Y := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ (TauCeti.CategoryTheory.zigzag_iff_nonempty_iso.1
    (zigzag_obj_of_zigzag (of C) h)).map Iso.hom⟩
  have key {x y : FreeGroupoid C} (f : x ⟶ y) : Zigzag (J := C) x.as.as y.as.as := by
    induction f with
    | homMk f => exact .of_hom f
    | inv _ h => exact h.symm
    | comp _ _ h h' => exact h.trans h'
  exact key f

end CategoryTheory.FreeGroupoid
