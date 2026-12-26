/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure

/-!
# Strict projective dimension bounds for finite flags

For arbitrary factors in an abelian category, passing to finite flags preserves
every strict bound, including zero.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace TauCeti.ExactStructure

/-- A uniform strict projective dimension bound holds on a class of objects
if and only if it holds on all objects filtered by this class. -/
theorem forall_hasProjectiveDimensionLT_iff_forall_of_hasFiniteFlag
    {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) (d : ℕ) :
    (∀ X, P X → HasProjectiveDimensionLT X d) ↔
      ∀ X, (abelian C).hasFiniteFlag P X → HasProjectiveDimensionLT X d := by
  let Q : ObjectProperty C := fun X ↦ HasProjectiveDimensionLT X d
  have : Q.ContainsZero :=
    ⟨0, isZero_zero _, hasProjectiveDimensionLT_of_ge (0 : C) 0 d (Nat.zero_le d)⟩
  have hQ : (abelian C).IsExtensionClosed Q :=
    (isExtensionClosed_abelian_iff _).mpr
      ⟨fun hS h₁ h₃ ↦ hS.hasProjectiveDimensionLT_X₂ d h₁ h₃⟩
  exact (hasFiniteFlag_le_iff (P := P) hQ).symm

end TauCeti.ExactStructure
