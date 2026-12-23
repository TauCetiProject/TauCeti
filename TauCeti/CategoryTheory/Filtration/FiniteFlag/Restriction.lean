/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

/-!
# Restricting finite flags by a test on quotients

Test an object for a property forcing every quotient from an indexed family
to have an allowed label. If the test passes to the kernel after removing
such a quotient, then it detects every factor in a finite flag.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {I : Type*} {F : I → C} {s r : Set I} {M : C}

/-- Restrict a flag using a property that detects allowed quotients
and passes to the preceding terms of the flag. -/
theorem hasFiniteFlag.restrict_of_epi_mem (h : E.hasFiniteFlag (ObjectProperty.ofObjOn F r) M)
    {Q : ObjectProperty C} (hM : Q M)
    (hq : ∀ ⦃X⦄, Q X → ∀ i ∈ r, ∀ q : X ⟶ F i, Epi q → i ∈ s)
    (he : ∀ ⦃S : ShortComplex C⦄, E.Conflation S → ObjectProperty.ofObjOn F s S.X₃ →
      Q S.X₂ → Q S.X₁) :
    E.hasFiniteFlag (ObjectProperty.ofObjOn F s) M := by
  let P := ObjectProperty.ofObjOn F s
  refine h.induction_on (motive := fun X ↦ Q X → E.hasFiniteFlag P X)
    (fun hX _ ↦ (E.hasFiniteFlag P).prop_of_isZero hX) ?_ hM
  intro S hS ih h₃ h₂
  obtain ⟨i, hi, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff F).mp h₃
  have := (E.isKernelCokernelPair S hS).epi_g
  have hp : P S.X₃ := (ObjectProperty.ofObjOn_iff F).mpr
    ⟨i, hq h₂ i hi (S.g ≫ e.hom) inferInstance, ⟨e⟩⟩
  exact (E.isExtensionClosed_hasFiniteFlag P).prop_X₂ hS
    (ih (he hS hp h₂)) (E.le_hasFiniteFlag P _ hp)

end TauCeti.ExactStructure
