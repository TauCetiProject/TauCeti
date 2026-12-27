/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.ProjectiveDimension
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor

/-!
# Injective dimension bounds for finite flags

Apply the projective dimension criterion to the reversed flag in the opposite category.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.ObjectProperty

/-- An injective dimension bound on a subfamily holds on its entire isomorphism closure. -/
theorem forall_hasInjectiveDimensionLT_ofObjOn_iff
    {C : Type*} [Category* C] [Abelian C] {I : Type*} (F : I → C) (s : Set I) (d : ℕ) :
    (∀ i ∈ s, HasInjectiveDimensionLT (F i) d) ↔
      ∀ M, ofObjOn F s M → HasInjectiveDimensionLT M d := by
  refine ⟨fun h M hM ↦ ?_, fun h i hi ↦ h _ (ofObjOn_apply F hi)⟩
  obtain ⟨i, hi, ⟨e⟩⟩ := (ofObjOn_iff F).mp hM
  have := h i hi
  exact hasInjectiveDimensionLT_of_iso e.symm d

end CategoryTheory.ObjectProperty

namespace TauCeti.ExactStructure

/-- A uniform strict injective dimension bound, including zero, holds on a class of
objects exactly when it holds on all objects filtered by this class. -/
theorem forall_hasInjectiveDimensionLT_iff_forall_of_hasFiniteFlag
    {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C) (d : ℕ) :
    (∀ X, P X → HasInjectiveDimensionLT X d) ↔
      ∀ X, (abelian C).hasFiniteFlag P X → HasInjectiveDimensionLT X d := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ h X ((abelian C).le_hasFiniteFlag P X hX)⟩
  have hop : ∀ Y : Cᵒᵖ, P.op Y → HasProjectiveDimensionLT Y d :=
    fun Y hY ↦ (hasProjectiveDimensionLT_op_iff Y.unop d).mpr (h Y.unop hY)
  apply (hasProjectiveDimensionLT_op_iff X d).mp
  exact (forall_hasProjectiveDimensionLT_iff_forall_of_hasFiniteFlag P.op d).mp hop
    (Opposite.op X) (hasFiniteFlag_abelian_op_iff.mpr hX)

end TauCeti.ExactStructure
