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
for retract closure of flags with ordered factors. For an upper set of labels,
first-extension vanishing alone separates the flag into two parts, and Hom vanishing
alone makes the separation functorial.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C] [Abelian C]

/-- If first extensions from `Θ i` to `Θ j` vanish unless `i ≤ j`, then for any upper set
of labels a filtered object has a subobject filtered by those labels, with quotient
filtered by the complementary labels. -/
theorem exists_shortExact_of_isUpperSet [HasExt.{t} C] (Θ : I → C)
    (he : ∀ i j, ¬ i ≤ j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0)
    {s : Set I} (hs : IsUpperSet s) {X : C}
    (hX : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ) X) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
      (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj (fun j : s ↦ Θ j)) A ∧
      (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj (fun j : ↥sᶜ ↦ Θ j)) B := by
  let P := ObjectProperty.ofObj (fun j : s ↦ Θ j)
  let Q := ObjectProperty.ofObj (fun j : ↥sᶜ ↦ Θ j)
  have sub : ObjectProperty.ofObj Θ ≤ P ⊔ Q := by
    rintro _ ⟨i⟩
    by_cases hi : i ∈ s
    · exact Or.inl (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : s))
    · exact Or.inr (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : ↥sᶜ))
  have h' := (ExactStructure.abelian C).hasFiniteFlag_monotone sub _ hX
  simp only [← ExactStructure.abelian_conflation]
  refine h'.exists_conflation_of_sup ?_
  rintro @⟨A, M, B, a, b, w⟩ hS ⟨i⟩ ⟨j⟩
  exact ((abelian_conflation _).mp hS).nonempty_splitting_of_ext_eq_zero
    (he i j fun hij ↦ j.property (hs hij i.property))

/-- Suppose maps from `Θ i` to `Θ j` vanish unless `i ≤ j`. If the first term of `S` is
filtered by an upper set of labels and the last term of `T` by its complement, every map
of middle terms extends uniquely to a morphism of short exact sequences from `S` to `T`. -/
theorem existsUnique_hom_of_isUpperSet (Θ : I → C)
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    {s : Set I} (hs : IsUpperSet s) {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj
      (fun j : s ↦ Θ j)) S.X₁)
    (h₃ : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj
      (fun j : ↥sᶜ ↦ Θ j)) T.X₃) (f : S.X₂ ⟶ T.X₂) : ∃! φ : S ⟶ T, φ.τ₂ = f := by
  refine existsUnique_hom_of_hasFiniteFlag ((abelian_conflation _).mpr hS)
    ((abelian_conflation _).mpr hT) h₁ h₃ ?_ f
  rintro _ _ ⟨i⟩ ⟨j⟩
  exact ho i j fun hij ↦ j.property (hs hij i.property)

/-- Objects filtered by `Θ` are closed under retracts if the factors have local
endomorphism rings and nonzero maps and first extensions respect the weak and strict
orders, respectively. The labels need not represent distinct isomorphism classes. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_ext_eq_zero [HasExt.{t} C] (Θ : I → C)
    (hl : ∀ i, IsLocalRing (End (Θ i)))
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) :
    ((ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian C).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ hl ho ?_
  intro i j hij M a b w h
  exact ((abelian_conflation _).mp h).nonempty_splitting_of_ext_eq_zero (he i j hij)

end TauCeti.ExactStructure
