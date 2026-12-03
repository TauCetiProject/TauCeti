/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Projective objects: closure properties and coproducts

The object property `CategoryTheory.isProjective C` of being projective is closed under
isomorphisms, so it can serve as the resolving property of finite resolutions, which are
transported along isomorphisms. It is also stable under retracts, contains a zero object, and,
in a category with binary biproducts, is closed under binary products. These are the closure
properties under which the ideal of morphisms factoring through a projective object has an
elementwise description (`CategoryTheory.ObjectProperty.mem_factorIdeal_iff`).

The point of any colimit cofan of a family of projective objects is projective. Mathlib's
instance for the chosen coproduct `∐ X` requires the index type to live in the universe of the
morphisms of the category; the version here accepts any colimit cofan with any index type, for
instance a coproduct of a sequence of modules indexed by `ℕ` in `ModuleCat.{v} R`.

In a category with enough projectives, a class containing every projective gives an epimorphism
onto each object. The dual construction gives monomorphisms into a class containing the injectives
when there are enough injectives.

Objects that are both projective and injective are closed under binary biproducts
(`CategoryTheory.projective_and_injective_biprod`).
-/

public section

open CategoryTheory Limits ZeroObject

namespace CategoryTheory

variable {C : Type*} [Category* C]

/-- The injective object property becomes the projective object property in the opposite
category. -/
theorem op_isInjective : (isInjective C).op = isProjective Cᵒᵖ := by
  ext X
  exact Injective.injective_iff_projective_op (J := X.unop)

namespace ObjectProperty

/-- In a category with enough projectives, a property containing every projective object provides
an epimorphism onto every object. -/
theorem exists_epi_of_contains_projectives (P : ObjectProperty C) [EnoughProjectives C]
    (h : ∀ (X : C) [Projective X], P X) (X : C) :
    ∃ (Y : C) (f : Y ⟶ X), P Y ∧ Epi f := by
  obtain ⟨p⟩ := EnoughProjectives.presentation X
  exact ⟨p.p, p.f, h p.p, p.epi⟩

/-- In a category with enough injectives, a property containing every injective object provides
a monomorphism from every object. -/
theorem exists_mono_of_contains_injectives (P : ObjectProperty C) [EnoughInjectives C]
    (h : ∀ (X : C) [Injective X], P X) (X : C) :
    ∃ (Y : C) (f : X ⟶ Y), P Y ∧ Mono f := by
  obtain ⟨p⟩ := EnoughInjectives.presentation X
  exact ⟨p.J, p.f, h p.J, p.mono⟩

end ObjectProperty

/-- Being projective is invariant under isomorphism. -/
instance isClosedUnderIsomorphisms_isProjective : (isProjective C).IsClosedUnderIsomorphisms :=
  ⟨fun e h => @Projective.of_iso _ _ _ _ e h⟩

/-- A retract of a projective object is projective. -/
instance isStableUnderRetracts_isProjective : (isProjective C).IsStableUnderRetracts :=
  ⟨fun r h => @Retract.projective _ _ _ _ r h⟩

/-- A zero object is projective. -/
instance containsZero_isProjective [HasZeroObject C] : (isProjective C).ContainsZero :=
  ⟨⟨0, isZero_zero C, Projective.zero_projective⟩⟩

/-- In a category with binary biproducts, a binary product of projective objects is projective,
since it is a biproduct. -/
instance isClosedUnderBinaryProducts_isProjective [HasZeroMorphisms C] [HasBinaryBiproducts C] :
    (isProjective C).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _
    fun _ _ (_ : Projective _) (_ : Projective _) => inferInstance

namespace Projective

/-- The point of a colimit cofan of projective objects is projective. -/
theorem of_isColimit_cofan {ι : Type*} {X : ι → C} [∀ i, Projective (X i)] {c : Cofan X}
    (hc : IsColimit c) : Projective c.pt where
  factors f e _ := ⟨Cofan.IsColimit.desc hc fun i ↦ factorThru (c.inj i ≫ f) e,
    Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by simp⟩

end Projective

/-- Objects that are both projective and injective are closed under binary biproducts. -/
theorem projective_and_injective_biprod {C : Type*} [Category* C] [HasZeroMorphisms C] (A B : C)
    [HasBinaryBiproduct A B] (hA : Projective A ∧ Injective A) (hB : Projective B ∧ Injective B) :
    Projective (A ⊞ B) ∧ Injective (A ⊞ B) := by
  obtain ⟨_, _⟩ := hA
  obtain ⟨_, _⟩ := hB
  exact ⟨inferInstance, inferInstance⟩

end CategoryTheory
