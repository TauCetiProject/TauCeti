/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Fullness from epimorphic presentations

A faithful functor preserving zero morphisms and epimorphisms is surjective on morphisms
out of an object whenever it is surjective out of an epimorphic presentation of that object.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms] [F.PreservesEpimorphisms]

/-- Surjectivity on morphisms out of an epimorphic presentation descends to its quotient. -/
theorem map_surjective_of_epi {P X Y : C} (p : P ⟶ X) [Epi p]
    (hP : Function.Surjective (F.map : (P ⟶ Y) → (F.obj P ⟶ F.obj Y))) :
    Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  intro f
  obtain ⟨g, hg⟩ := hP (F.map p ≫ f)
  have hk : kernel.ι p ≫ g = 0 := by
    apply F.map_injective
    rw [F.map_comp, hg, ← Category.assoc, ← F.map_comp,
      kernel.condition, F.map_zero, zero_comp, F.map_zero]
  refine ⟨Abelian.epiDesc p g hk, ?_⟩
  apply (cancel_epi (F.map p)).1
  rw [← F.map_comp, Abelian.comp_epiDesc, hg]

end CategoryTheory.Functor
