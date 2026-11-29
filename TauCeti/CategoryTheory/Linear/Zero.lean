/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Zero objects and Hom finiteness in linear categories

In an `R`-linear category, the morphism space `X ⟶ Y` is subsingleton—and hence a finitely
generated `R`-module—whenever either `X` or `Y` is a zero object
(`CategoryTheory.Linear.moduleFinite_hom_of_isZero`).
-/

public section

namespace CategoryTheory.Linear

open CategoryTheory.Limits

universe t v u

variable {R : Type t} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- If either the source or the target is a zero object in an `R`-linear category, then the
morphism module `X ⟶ Y` is a finite `R`-module. -/
theorem moduleFinite_hom_of_isZero {X Y : C} (h : IsZero X ∨ IsZero Y) :
    Module.Finite R (X ⟶ Y) := by
  have : Subsingleton (X ⟶ Y) := by
    rcases h with hX | hY
    · exact ⟨fun f g ↦ (hX.eq_of_src f 0).trans (hX.eq_of_src g 0).symm⟩
    · exact ⟨fun f g ↦ (hY.eq_of_tgt f 0).trans (hY.eq_of_tgt g 0).symm⟩
  infer_instance

end CategoryTheory.Linear
