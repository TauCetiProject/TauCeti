/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Opposites
import TauCeti.CategoryTheory.EpiMono

/-!
# Minimal morphisms

A morphism is right minimal when every endomorphism of its source fixing it is invertible.
Left minimality is the dual condition. When two right minimal morphisms into a common target
factor through each other, each of the factorizing morphisms is an isomorphism.

Precomposing by an isomorphism preserves right minimality, and postcomposing by an isomorphism
preserves left minimality.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Chapter I, Section 2, Proposition 2.1 and its dual (pp. 6–8).
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A morphism is right minimal if every endomorphism of its source fixing it is invertible. -/
@[to_dual (reorder := X M) IsLeftMinimal
  /-- A morphism is left minimal if every endomorphism of its target fixing it is invertible. -/]
def IsRightMinimal {X M : C} (f : X ⟶ M) : Prop :=
  ∀ a : X ⟶ X, a ≫ f = f → IsIso a

/-- A morphism is right minimal exactly when every endomorphism fixing it is invertible. -/
@[to_dual (reorder := X M) isLeftMinimal_iff
  /-- A morphism is left minimal exactly when every endomorphism fixing it is invertible. -/]
theorem isRightMinimal_iff {X M : C} {f : X ⟶ M} :
    IsRightMinimal f ↔ ∀ a : X ⟶ X, a ≫ f = f → IsIso a :=
  Iff.rfl

/-- To prove right minimality, show that every endomorphism fixing the morphism is invertible. -/
@[to_dual (reorder := X M)
  /-- To prove left minimality, show that every endomorphism fixing the morphism is invertible. -/]
theorem IsRightMinimal.mk {X M : C} {f : X ⟶ M}
    (h : ∀ a : X ⟶ X, a ≫ f = f → IsIso a) : IsRightMinimal f :=
  isRightMinimal_iff.mpr h

/-- An endomorphism fixing a right minimal morphism is invertible. -/
@[to_dual (reorder := X M)
  /-- An endomorphism fixing a left minimal morphism is invertible. -/]
theorem IsRightMinimal.isIso {X M : C} {f : X ⟶ M} (hf : IsRightMinimal f)
    (a : X ⟶ X) (ha : a ≫ f = f) : IsIso a :=
  isRightMinimal_iff.mp hf a ha

/-- Passing to the opposite category turns left minimality into right minimality. -/
@[simp]
theorem isRightMinimal_op_iff {M X : C} (f : M ⟶ X) :
    IsRightMinimal f.op ↔ IsLeftMinimal f := by
  constructor
  · intro hf
    refine IsLeftMinimal.mk fun a ha ↦ (isIso_op_iff a).mp (hf.isIso a.op ?_)
    simpa only [op_comp] using congrArg Quiver.Hom.op ha
  · intro hf
    refine IsRightMinimal.mk fun a ha ↦ (isIso_unop_iff a).mp (hf.isIso a.unop ?_)
    simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop ha

/-- Precomposing a right minimal morphism with an isomorphism preserves right minimality. -/
@[to_dual (reorder := X Y M) comp_iso
  /-- Postcomposing a left minimal morphism with an isomorphism preserves left minimality. -/]
theorem IsRightMinimal.iso_comp {X Y M : C} {f : Y ⟶ M}
    (hf : IsRightMinimal f) (e : X ⟶ Y) [IsIso e] : IsRightMinimal (e ≫ f) :=
  IsRightMinimal.mk fun u hu ↦ by
    have := hf.isIso (inv e ≫ u ≫ e) (by simp [hu])
    simpa using (inferInstance : IsIso (e ≫ (inv e ≫ u ≫ e) ≫ inv e))

/-- A factorization between two right minimal maps is invertible if there is also a factorization
in the reverse direction. -/
@[to_dual (reorder := X Y M)
  /-- A factorization between two left minimal maps is invertible if there is also a factorization
  in the reverse direction. -/]
theorem IsRightMinimal.isIso_of_factors {X Y M : C} {f : X ⟶ M} {g : Y ⟶ M}
    (hf : IsRightMinimal f) (hg : IsRightMinimal g)
    {a : X ⟶ Y} {b : Y ⟶ X} (ha : a ≫ g = f) (hb : b ≫ f = g) : IsIso a :=
  IsIso.of_isIso_comp_of_isIso_comp
    (hg.isIso _ (by rw [Category.assoc, ha, hb]))
    (hf.isIso _ (by rw [Category.assoc, hb, ha]))

end TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor that reflects isomorphisms also reflects right minimality. -/
@[to_dual (reorder := X M) isLeftMinimal_of_map
  /-- A functor that reflects isomorphisms also reflects left minimality. -/]
theorem isRightMinimal_of_map (F : C ⥤ D) [F.ReflectsIsomorphisms] {X M : C}
    (f : X ⟶ M) (h : TauCeti.IsRightMinimal (F.map f)) : TauCeti.IsRightMinimal f :=
  TauCeti.IsRightMinimal.mk fun a ha ↦ by
    have := h.isIso (F.map a) (by rw [← F.map_comp, ha])
    exact isIso_of_reflects_iso a F

end CategoryTheory.Functor
