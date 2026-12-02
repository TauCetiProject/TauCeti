/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Opposites
import TauCeti.CategoryTheory.EpiMono

/-!
# Minimal morphisms

A morphism is right minimal when every endomorphism of its source fixing it is invertible.
Left minimality is the dual condition. When two right minimal morphisms into a common target
factor through each other, each of the factorizing morphisms is an isomorphism.
-/

public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A morphism is right minimal if every endomorphism of its source fixing it is invertible. -/
@[expose, to_dual (reorder := X M) IsLeftMinimal
  /-- A morphism is left minimal if every endomorphism of its target fixing it is invertible. -/]
def IsRightMinimal {X M : C} (f : X ⟶ M) : Prop :=
  ∀ a : X ⟶ X, a ≫ f = f → IsIso a

/-- Passing to the opposite category turns left minimality into right minimality. -/
@[simp]
theorem isRightMinimal_op_iff {M X : C} (f : M ⟶ X) :
    IsRightMinimal f.op ↔ IsLeftMinimal f := by
  constructor
  · intro hf a h
    exact (isIso_op_iff a).mp (hf a.op (congrArg Quiver.Hom.op h))
  · intro hf a h
    exact (isIso_unop_iff a).mp (hf a.unop (congrArg Quiver.Hom.unop h))

/-- A factorization between two right minimal maps is invertible if there is also a factorization
in the reverse direction. -/
theorem IsRightMinimal.isIso_of_factors {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : IsRightMinimal f) (hg : IsRightMinimal g)
    {a : X ⟶ Y} {b : Y ⟶ X} (ha : a ≫ g = f) (hb : b ≫ f = g) : IsIso a :=
  IsIso.of_isIso_comp_of_isIso_comp
    (hg _ (by rw [Category.assoc, ha, hb])) (hf _ (by rw [Category.assoc, hb, ha]))

end CategoryTheory
