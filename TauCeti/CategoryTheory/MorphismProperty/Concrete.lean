/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Injective and surjective morphisms of a concrete category are stable under retracts
-/

public section

universe v u

namespace CategoryTheory.MorphismProperty

variable (C : Type u) [Category.{v} C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

/-- The injective morphisms of a concrete category are stable under retracts. -/
instance injective_isStableUnderRetracts :
    (MorphismProperty.injective C).IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    have hm : Mono ((forget C).map g) := by
      rw [mono_iff_injective]
      exact hg
    have hr := MorphismProperty.of_retract (P := monomorphisms (Type _))
      (h.map (forget C)) hm
    exact (mono_iff_injective _).1 hr

/-- The surjective morphisms of a concrete category are stable under retracts. -/
instance surjective_isStableUnderRetracts :
    (MorphismProperty.surjective C).IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    have he : Epi ((forget C).map g) := by
      rw [epi_iff_surjective]
      exact hg
    have hr := MorphismProperty.of_retract (P := epimorphisms (Type _))
      (h.map (forget C)) he
    exact (epi_iff_surjective _).1 hr

end CategoryTheory.MorphismProperty
