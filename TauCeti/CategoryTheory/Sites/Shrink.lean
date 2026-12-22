/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! # Shrinking type-valued presheaves

Shrinking the values of a presheaf preserves the sheaf condition. A sheaf of types with `w`-small
sections is the universe lift of the sheaf obtained by shrinking its sections to `Type w`
(`CategoryTheory.Sheaf.shrinkULiftIso`).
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

/-- A sheaf of types with `w`-small sections is the universe lift of the sheaf obtained by shrinking
its sections to `Type w`. -/
noncomputable def Sheaf.shrinkULiftIso {J : GrothendieckTopology C} (F : Sheaf J (Type (max w w')))
    [FunctorToTypes.Small.{w} F.obj] :
    (sheafCompose J uliftFunctor.{w', w}).obj
        ⟨FunctorToTypes.shrink.{w} F.obj, (Presheaf.isSheaf_shrink_iff J).2 F.property⟩ ≅ F :=
  ObjectProperty.isoMk _
    (NatIso.ofComponents fun X ↦ (Equiv.ulift.trans (equivShrink _).symm).toIso)

end CategoryTheory
