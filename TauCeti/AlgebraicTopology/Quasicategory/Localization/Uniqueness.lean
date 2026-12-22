/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization

/-!
# Uniqueness of localizations

Using the factorization theorem from `TauCeti.AlgebraicTopology.Quasicategory.Localization`,
this file detects equivalences between factorizations through a localization. Consequently two
localizations of the same simplicial set at the same marking, with quasicategory targets, are
related by a categorical equivalence,
compatible with their maps from the original simplicial set up to an equivalence edge.
The source simplicial set need not be a quasicategory. For maps between quasicategories,
localizing at the empty marking is equivalent to being a categorical equivalence.

## Main results

* `SSet.IsLocalization.nonempty_iso_comp_iff`: restriction along a localization detects
  isomorphisms between maps in the homotopy category of the functor quasicategory.
* `SSet.IsLocalization.nonempty_iso_comp_id_of_isEquivalence`: maps `g` and `h` with `a ≫ g`
  equivalent to `b` and `b ≫ h` equivalent to a localization `a` compose to a map equivalent to
  the identity.
* `SSet.IsLocalization.isCategoricalEquivalence_of_isEquivalence`: a compatible comparison map
  between localizations with quasicategory targets is a categorical equivalence.
* `SSet.IsLocalization.isCategoricalEquivalence_of_comp_eq`: the same for a comparison map that
  commutes strictly with the localization maps.
* `SSet.IsLocalization.exists_isCategoricalEquivalence`: any two such localizations admit a
  compatible categorical equivalence.
* `SSet.isLocalization_empty_iff`: a map between quasicategories localizes at the empty marking
  exactly when it is a categorical equivalence.

## References

* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
* J. Lurie, *Higher Topos Theory*, §1.2.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet.IsLocalization

variable {C D E : SSet.{u}} {W : Set (C _⦋1⦌)} {f : C ⟶ D}

/-- Two maps `g, h : D ⟶ E` from a localization into a quasicategory `E` are equivalent exactly
when their restrictions along the localization map are. -/
lemma nonempty_iso_comp_iff (hf : IsLocalization f W) [Quasicategory E] (g h : D ⟶ E) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ g)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ h))) ↔
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm h)) := by
  let F := mapHomotopyCategory ((pre f).app E)
  let hF := hf.fullyFaithfulMapHomotopyCategoryPreApp E
  have hg : F.obj (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g)) =
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ g)) := by
    simp [F]
  have hh : F.obj (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm h)) =
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (f ≫ h)) := by
    simp [F]
  exact ⟨fun ⟨e⟩ ↦ ⟨hF.preimageIso (eqToIso hg ≪≫ e ≪≫ (eqToIso hh).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(eqToIso hg).symm ≪≫ F.mapIso e ≪≫ eqToIso hh⟩⟩

/-- Let `a : C ⟶ A` be a localization with quasicategory target and `b : C ⟶ B` any map. Maps
`g : A ⟶ B` and `h : B ⟶ A` such that `a ≫ g` is equivalent to `b` and `b ≫ h` to `a` compose to a
map `g ≫ h` equivalent to the identity of `A`. -/
lemma nonempty_iso_comp_id_of_isEquivalence {A B : SSet.{u}} [Quasicategory A]
    {a : C ⟶ A} {b : C ⟶ B} (ha : IsLocalization a W) {g : A ⟶ B} {h : B ⟶ A}
    (α : Edge ((ihomObj₀Equiv _ _).symm (a ≫ g)) ((ihomObj₀Equiv _ _).symm b))
    (hα : α.IsEquivalence)
    (β : Edge ((ihomObj₀Equiv _ _).symm (b ≫ h)) ((ihomObj₀Equiv _ _).symm a))
    (hβ : β.IsEquivalence) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (g ≫ h)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (𝟙 A))) := by
  apply (ha.nonempty_iso_comp_iff _ _).1
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨α.map ((ihom C).map h), hα.map _⟩
  obtain ⟨j⟩ := HomotopyCategory.nonempty_iso_mk_iff.2 ⟨β, hβ⟩
  have hv (k : C ⟶ B) : ((ihom C).map h).app _ ((ihomObj₀Equiv _ _).symm k) =
      (ihomObj₀Equiv _ _).symm (k ≫ h) :=
    (Equiv.eq_symm_apply _).2 (by simp)
  simp only [hv] at i
  simpa only [Category.assoc, Category.comp_id] using Nonempty.intro (i ≪≫ j)

/-- A comparison map between localizations of the same simplicial set at the same marking,
with quasicategory targets, is a categorical equivalence if it commutes up to an equivalence
edge with the localization maps. -/
theorem isCategoricalEquivalence_of_isEquivalence [Quasicategory D] [Quasicategory E]
    (hf : IsLocalization f W) {f' : C ⟶ E} (hf' : IsLocalization f' W) (g : D ⟶ E)
    (α : Edge ((ihomObj₀Equiv _ _).symm (f ≫ g)) ((ihomObj₀Equiv _ _).symm f'))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩) (Y := ⟨E, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  obtain ⟨h, β, hβ⟩ := hf'.exists_factorization_up_to_equivalence f hf.isEquivalence_map
  obtain ⟨η, hη⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hf α hα β hβ)
  obtain ⟨ε, hε⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hf' β hβ α hα)
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk h) hη hε

/-- A comparison map between localizations of the same simplicial set at the same marking,
with quasicategory targets, is a categorical equivalence if it commutes with the localization
maps. -/
theorem isCategoricalEquivalence_of_comp_eq [Quasicategory D] [Quasicategory E]
    (hf : IsLocalization f W) {f' : C ⟶ E} (hf' : IsLocalization f' W) {g : D ⟶ E}
    (h : f ≫ g = f') :
    QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩) (Y := ⟨E, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  subst h
  exact hf.isCategoricalEquivalence_of_isEquivalence hf' g (Edge.id _) (Edge.isEquivalence_id _)

/-- Any two localizations of the same simplicial set at the same marking, with quasicategory
targets, are related by a categorical equivalence compatible with the localization maps up to
an equivalence edge. -/
theorem exists_isCategoricalEquivalence [Quasicategory D] [Quasicategory E]
    (hf : IsLocalization f W) {f' : C ⟶ E} (hf' : IsLocalization f' W) :
    ∃ g : D ⟶ E,
      QCat.IsCategoricalEquivalence (X := ⟨D, inferInstance⟩) (Y := ⟨E, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (f ≫ g)) ((ihomObj₀Equiv _ _).symm f'),
        e.IsEquivalence := by
  obtain ⟨g, α, hα⟩ := hf.exists_factorization_up_to_equivalence f' hf'.isEquivalence_map
  exact ⟨g, hf.isCategoricalEquivalence_of_isEquivalence hf' g α hα, α, hα⟩

end SSet.IsLocalization

namespace SSet

/-- Between quasicategories, localizations at the empty marking are exactly categorical
equivalences. -/
@[simp]
theorem isLocalization_empty_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (f : C ⟶ D) : IsLocalization f ∅ ↔
      QCat.IsCategoricalEquivalence (X := ⟨C, inferInstance⟩) (Y := ⟨D, inferInstance⟩)
        (ObjectProperty.homMk f) := by
  have hid : IsLocalization (𝟙 C) ∅ := isLocalization_id ∅ (by simp)
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨g, hg, e, he⟩ := hid.exists_isCategoricalEquivalence hf
    have hs : (ihomObj₀Equiv C D).symm (𝟙 C ≫ g) = (ihomObj₀Equiv C D).symm g := by simp
    exact hg.of_isEquivalence (e.ofEq hs rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  · simpa only [Category.id_comp] using (IsLocalization.comp_iff (f := 𝟙 C) hf).2 hid

end SSet
