/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adhesive.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pushout

/-!
# Pushout-products of weak homotopy equivalences

The pushout-product of a weak homotopy equivalence of simplicial sets with a
monomorphism is a weak homotopy equivalence. Tensoring preserves weak homotopy
equivalences by the tensor-hom adjunction, since mapping into a Kan complex
gives a Kan complex. The pushout-product assertion follows by cobase change
and two out of three.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed

namespace SSet

variable {X Y A B : SSet.{u}}

/-- Tensoring on the left preserves weak homotopy equivalences. -/
lemma isWeakHomotopyEquivalence_whiskerLeft (A : SSet.{u}) (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : IsWeakHomotopyEquivalence (A ◁ f) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro Z _
  constructor
  · intro g
    obtain ⟨k, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy f (curry g)
    exact ⟨uncurry k, ⟨by simpa only [uncurry_natural_left, uncurry_curry] using H.uncurry⟩⟩
  · rintro g g' ⟨H⟩
    have h := H.curry
    rw [curry_natural_left, curry_natural_left] at h
    obtain ⟨K⟩ := IsWeakHomotopyEquivalence.nonempty_homotopy f ⟨h⟩
    exact ⟨by simpa only [uncurry_curry] using K.uncurry⟩

/-- Tensoring on the right preserves weak homotopy equivalences. -/
lemma isWeakHomotopyEquivalence_whiskerRight (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (A : SSet.{u}) : IsWeakHomotopyEquivalence (f ▷ A) := by
  have : IsWeakHomotopyEquivalence (A ◁ f) := isWeakHomotopyEquivalence_whiskerLeft A f
  have : IsWeakHomotopyEquivalence (f ▷ A ≫ (β_ Y A).hom) := by
    rw [BraidedCategory.braiding_naturality_left]
    infer_instance
  exact IsWeakHomotopyEquivalence.of_postcomp _ (β_ Y A).hom

/-- The pushout-product with a monomorphism preserves weak homotopy equivalences
for any choice of the pushout. -/
lemma isWeakHomotopyEquivalence_pushoutObjObj_ι {f : X ⟶ Y} [IsWeakHomotopyEquivalence f]
    {i : A ⟶ B} [Mono i] (sq : (curriedTensor _).PushoutObjObj f i) :
    IsWeakHomotopyEquivalence sq.ι := by
  have : Mono (((curriedTensor _).obj X).map i) := (tensorLeft X).map_mono i
  have : IsWeakHomotopyEquivalence (((curriedTensor _).map f).app A) :=
    isWeakHomotopyEquivalence_whiskerRight f A
  have : IsWeakHomotopyEquivalence sq.inr :=
    isWeakHomotopyEquivalence_inl_of_isPushout sq.isPushout.flip
  have : IsWeakHomotopyEquivalence (sq.inr ≫ sq.ι) := by
    rw [sq.inr_ι]
    exact isWeakHomotopyEquivalence_whiskerRight f B
  exact IsWeakHomotopyEquivalence.of_precomp sq.inr sq.ι

/-- The pushout-product of a weak homotopy equivalence of simplicial sets with a
monomorphism is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_pushoutProduct (f : X ⟶ Y) [IsWeakHomotopyEquivalence f]
    (i : A ⟶ B) [Mono i] : IsWeakHomotopyEquivalence (Arrow.mk f □ Arrow.mk i).hom :=
  isWeakHomotopyEquivalence_pushoutObjObj_ι
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor _) f i)

/-- For two monomorphisms of simplicial sets the pushout-product is a monomorphism. -/
lemma mono_pushoutProduct (f : X ⟶ Y) [Mono f] (i : A ⟶ B) [Mono i] :
    Mono (Arrow.mk f □ Arrow.mk i).hom := by
  have : Mono (Arrow.mk f).hom := ‹Mono f›
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  infer_instance

end SSet
