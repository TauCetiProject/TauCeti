/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion

/-!
# Detecting equivalences of functor quasicategories on homotopy categories

For a map `f : A ⟶ B` of arbitrary simplicial sets, precomposition gives a map
`Fun(B, Q) ⟶ Fun(A, Q)` of quasicategories for each quasicategory `Q`. Suppose
these maps induce equivalences on homotopy categories for every such `Q`.
Then they are categorical equivalences.

We use the criterion for localization on equivalence classes of diagrams with
the empty marking. Essential surjectivity gives extension up to equivalence.
Full faithfulness detects equivalence between extensions.
-/

open CategoryTheory MonoidalClosed Simplicial

universe u

namespace SSet

variable {A B : SSet.{u}}

/-- For the empty marking the universal property of a localization gives an
equivalence with the entire functor quasicategory. -/
public theorem IsLocalization.isCategoricalEquivalence_pre_app {f : A ⟶ B}
    (hf : IsLocalization f ∅) (Q : SSet.{u}) [Q.Quasicategory] :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom B).obj Q, inferInstance⟩)
      (Y := ⟨(ihom A).obj Q, inferInstance⟩) (ObjectProperty.homMk ((pre f).app Q)) := by
  let I := functorsInverting (∅ : Set (A _⦋1⦌)) Q
  have hI : I = ⊤ := by
    rw [show I = _ from functorsInverting_def _ _]
    exact top_le_iff.1 ((le_fullEnhancedSubcategory_iff _ _).2 fun _ _ _ hw ↦ False.elim hw)
  have : IsIso I.ι := by
    rw [hI]
    exact (Subcomplex.topIso _).isIso_hom
  let i : (⟨I, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom A).obj Q, inferInstance⟩ :=
    ObjectProperty.homMk I.ι
  have : IsIso i := ⟨ObjectProperty.homMk (inv I.ι), by ext1; simp [i], by ext1; simp [i]⟩
  rw [← functorsInverting.precomp_ι f hf.isIso_homotopyCategoryHomMk_map Q]
  exact (hf.isCategoricalEquivalence Q).comp (.of_isIso i)

/-- A map of simplicial sets is a localization at the empty marking if and only if
precomposition induces an equivalence on homotopy categories of diagrams for every
quasicategory of values. Neither simplicial set needs to be a quasicategory. -/
public theorem isLocalization_empty_iff_isEquivalence_hoFunctor_map_pre (f : A ⟶ B) :
    IsLocalization f ∅ ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence := by
  refine ⟨fun hf Q _ ↦ (hf.isCategoricalEquivalence_pre_app Q).isEquivalence_mapHomotopyCategory,
    fun h ↦ isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.2
      ⟨by simp, fun Q _ ↦ ?_⟩⟩
  let F := mapHomotopyCategory ((pre f).app Q)
  have : F.IsEquivalence := h Q
  constructor
  · intro g _
    obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F
      (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))
    obtain ⟨v, rfl⟩ := (HomotopyCategory.objEquiv (X := (ihom B).obj Q)).symm.surjective x
    obtain ⟨k, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
    refine ⟨k, ⟨?_⟩⟩
    simpa [F] using e
  · rintro g g' ⟨e⟩
    exact ⟨F.preimageIso (by simpa [F] using e)⟩

end SSet
