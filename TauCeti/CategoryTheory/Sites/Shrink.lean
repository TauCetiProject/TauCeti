/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.Sheaf

/-! # Shrinking type-valued presheaves

Shrinking the values of a presheaf preserves the sheaf condition.
-/

public section

universe w w' v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w'} [FunctorToTypes.Small.{w} P]

/-- Shrinking the values of a presheaf does not change the sheaf condition. -/
@[simp]
theorem Presheaf.isSheaf_shrink_iff (J : GrothendieckTopology C) :
    Presheaf.IsSheaf J (FunctorToTypes.shrink.{w} P) ↔ Presheaf.IsSheaf J P := by
  rw [isSheaf_iff_isSheaf_of_type, isSheaf_iff_isSheaf_of_type]
  exact (Presieve.isSheaf_iff_of_nat_equiv (P₁ := P) (P₂ := FunctorToTypes.shrink.{w} P)
    (fun {X} ↦ equivShrink (P.obj (op X))) (fun f x ↦ by simp [FunctorToTypes.shrink_map])).symm

end CategoryTheory
