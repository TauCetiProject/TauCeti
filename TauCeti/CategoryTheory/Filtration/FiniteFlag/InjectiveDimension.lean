/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.ProjectiveDimension
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor

/-!
# Injective dimension bounds for finite flags

In an abelian category, a uniform strict injective dimension bound on objects
with finite flags can be checked on the allowed factors alone. This includes
the bound zero. The proof applies the projective dimension criterion to reversed flags.
-/

public section

open CategoryTheory Opposite TauCeti.ExactStructure

namespace CategoryTheory.ObjectProperty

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

end CategoryTheory.ObjectProperty
