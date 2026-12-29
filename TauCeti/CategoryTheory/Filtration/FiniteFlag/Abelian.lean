/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Realization
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ordered

/-!
# Summands of filtered objects in an abelian category

In the abelian setting, first-extension vanishing gives the splitting hypothesis
for retract closure of flags with ordered factors. To separate a flag at a subset
of labels, it suffices that first extensions vanish from that subset to its complement.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {I : Type w} {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C]

/-- If first extensions from labels in `s` to labels outside `s` vanish, a filtered object
has a subobject filtered by `s` with quotient filtered by the complementary labels. -/
theorem exists_shortExact_of_ext_eq_zero (Θ : I → C) {s : Set I}
    (he : ∀ i ∈ s, ∀ j ∉ s, ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0)
    {X : C} (hX : filteredBy Θ Set.univ X) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
      filteredBy Θ s A ∧ filteredBy Θ sᶜ B := by
  rw [filteredBy, ObjectProperty.ofObjOn_univ, hasFiniteFlag_isoClosure] at hX
  let P := ObjectProperty.ofObj (fun j : s ↦ Θ j)
  let Q := ObjectProperty.ofObj (fun j : ↥sᶜ ↦ Θ j)
  have sub : ObjectProperty.ofObj Θ ≤ P ⊔ Q := by
    rintro _ ⟨i⟩
    by_cases hi : i ∈ s
    · exact Or.inl (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : s))
    · exact Or.inr (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : ↥sᶜ))
  have h' := (ExactStructure.abelian C).hasFiniteFlag_monotone sub _ hX
  simp only [← abelian_conflation, filteredBy, ObjectProperty.ofObjOn, hasFiniteFlag_isoClosure]
  refine h'.exists_conflation_of_sup ?_
  rintro @⟨A, M, B, a, b, w⟩ hS ⟨i⟩ ⟨j⟩
  exact ((abelian_conflation _).mp hS).nonempty_splitting_of_ext_eq_zero
    (he i i.property j j.property)

/-- If first extensions from `Θ i` to `Θ j` vanish unless `i ≤ j`, then for any upper set
of labels a filtered object has a subobject filtered by those labels, with quotient
filtered by the complementary labels. -/
theorem exists_shortExact_of_isUpperSet [LE I] (Θ : I → C)
    (he : ∀ i j, ¬ i ≤ j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0)
    {s : Set I} (hs : IsUpperSet s) {X : C} (hX : filteredBy Θ Set.univ X) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
      filteredBy Θ s A ∧ filteredBy Θ sᶜ B :=
  exists_shortExact_of_ext_eq_zero Θ (s := s)
    (fun i hi j hj ↦ he i j fun hij ↦ hj (hs hij hi)) hX

/-- Objects filtered by `Θ` are closed under retracts if the factors have local
endomorphism rings and nonzero maps and first extensions respect the weak and strict
orders, respectively. The labels need not represent distinct isomorphism classes. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_ext_eq_zero [Preorder I] (Θ : I → C)
    (hl : ∀ i, IsLocalRing (End (Θ i)))
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) :
    ((ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian C).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ hl ho ?_
  intro i j hij M a b w h
  exact ((abelian_conflation _).mp h).nonempty_splitting_of_ext_eq_zero (he i j hij)

end TauCeti.ExactStructure
