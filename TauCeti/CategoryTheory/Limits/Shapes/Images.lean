/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Transfer and uniqueness of strong epi-mono factorizations

An equivalence of categories transfers the `StrongEpiCategory` property, and wide subcategories
inherit `StrongEpiCategory` and `HasStrongEpiMonoFactorisations` under suitable cancellation
hypotheses. In a skeletal category whose endomorphism isomorphisms are all identities, strong
epi-mono factorizations—and hence, in a `StrongEpiCategory`, all epi-mono factorizations—are
unique up to the identity equality on the intermediate object.

## Main results

* `CategoryTheory.Functor.strongEpiCategory_imp_of_isEquivalence`: an equivalence of categories
  transfers `StrongEpiCategory`.
* `CategoryTheory.Limits.StrongEpiMonoFactorisation.obj_eq_of_skeletal`: two strong epi-mono
  factorizations of the same morphism in a skeletal category have equal intermediate objects.
* `CategoryTheory.Limits.StrongEpiMonoFactorisation.eq_of_skeletal` and
  `CategoryTheory.Limits.epi_mono_factorisation_unique_of_skeletal`: in a skeletal category whose
  only endo-isomorphisms are identities, strong epi-mono (and, under `StrongEpiCategory`, general
  epi-mono) factorizations of the same morphism are unique.
* `CategoryTheory.MorphismProperty.strongEpiCategory_wideSubcategory` and
  `CategoryTheory.MorphismProperty.hasStrongEpiMonoFactorisations_wideSubcategory`: inheritance of
  `StrongEpiCategory` and `HasStrongEpiMonoFactorisations` by a wide subcategory.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory Limits

/-- An equivalence of categories transfers `StrongEpiCategory`. -/
theorem strongEpiCategory_imp_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] [StrongEpiCategory C] : StrongEpiCategory D where
  strongEpi_of_epi {X Y} f _ := by
    have : Epi (F.inv.map f) := F.inv.map_epi f
    have : StrongEpi (F.inv.map f) := strongEpi_of_epi _
    have : StrongEpi (F.map (F.inv.map f)) := Adjunction.strongEpi_map_of_isEquivalence _
    have hf : f = F.asEquivalence.counitIso.inv.app X ≫ F.map (F.inv.map f) ≫
        F.asEquivalence.counitIso.hom.app Y := by
      simp [Category.assoc]
    rw [hf]
    exact strongEpi_comp _ _

end CategoryTheory.Functor

namespace CategoryTheory.Limits

/-- Two strong epi-mono factorizations of the same morphism in a skeletal category have equal
intermediate objects. -/
theorem StrongEpiMonoFactorisation.obj_eq_of_skeletal {C : Type*} [Category* C] (hS : Skeletal C)
    {X Y : C} {f : X ⟶ Y} (F₁ F₂ : StrongEpiMonoFactorisation f) : F₁.I = F₂.I :=
  hS ⟨IsImage.isoExt F₁.toMonoIsImage F₂.toMonoIsImage⟩

/-- In a skeletal category whose only endo-isomorphisms are identities, any two strong epi-mono
factorizations of the same morphism agree on their intermediate object and factors. -/
theorem StrongEpiMonoFactorisation.eq_of_skeletal {C : Type*} [Category* C] (hS : Skeletal C)
    (hIso : ∀ {Z : C} (g : Z ⟶ Z) [IsIso g], g = 𝟙 Z) {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : StrongEpiMonoFactorisation f) :
    ∃ h : F₁.I = F₂.I, F₁.e ≫ eqToHom h = F₂.e ∧ F₁.m = eqToHom h ≫ F₂.m := by
  let e := IsImage.isoExt F₁.toMonoIsImage F₂.toMonoIsImage
  have hI : F₁.I = F₂.I := hS ⟨e⟩
  have he_hom : e.hom = eqToHom hI := by
    have hIso' : IsIso (eqToHom hI.symm ≫ e.hom) := inferInstance
    have h1 := hIso (eqToHom hI.symm ≫ e.hom)
    simpa [Category.assoc] using congrArg (eqToHom hI ≫ ·) h1
  refine ⟨hI, ?_, ?_⟩
  · rw [← he_hom]
    exact IsImage.e_isoExt_hom F₁.toMonoIsImage F₂.toMonoIsImage
  · rw [← he_hom]
    exact (IsImage.lift_fac F₁.toMonoIsImage F₂.toMonoFactorisation).symm

/-- In a skeletal `StrongEpiCategory` whose only endo-isomorphisms are identities, epi-mono
factorizations of the same morphism are unique. -/
theorem epi_mono_factorisation_unique_of_skeletal {C : Type*} [Category* C] [StrongEpiCategory C]
    (hS : Skeletal C) (hIso : ∀ {Z : C} (g : Z ⟶ Z) [IsIso g], g = 𝟙 Z)
    {X Y I₁ I₂ : C} {f : X ⟶ Y} (e₁ : X ⟶ I₁) (m₁ : I₁ ⟶ Y) [Epi e₁] [Mono m₁]
    (fac₁ : e₁ ≫ m₁ = f) (e₂ : X ⟶ I₂) (m₂ : I₂ ⟶ Y) [Epi e₂] [Mono m₂]
    (fac₂ : e₂ ≫ m₂ = f) :
    ∃ h : I₁ = I₂, e₁ ≫ eqToHom h = e₂ ∧ m₁ = eqToHom h ≫ m₂ :=
  StrongEpiMonoFactorisation.eq_of_skeletal hS hIso
    { I := I₁, m := m₁, m_mono := inferInstance, e := e₁, e_strong_epi := strongEpi_of_epi e₁,
      fac := fac₁ }
    { I := I₂, m := m₂, m_mono := inferInstance, e := e₂, e_strong_epi := strongEpi_of_epi e₂,
      fac := fac₂ }

end CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

open Limits

/-- A multiplicative wide subcategory of a `StrongEpiCategory` whose monomorphisms and
epimorphisms are reflected by the ambient category is itself a `StrongEpiCategory` when `P`
cancels along monomorphisms on the right. -/
theorem strongEpiCategory_wideSubcategory {C : Type*} [Category* C] [StrongEpiCategory C]
    (P : MorphismProperty C) [P.IsMultiplicative]
    [P.HasOfPostcompProperty (monomorphisms C)]
    (hmono : ∀ {X Y : WideSubcategory P} (f : X ⟶ Y), Mono f → Mono f.hom)
    (hepi : ∀ {X Y : WideSubcategory P} (f : X ⟶ Y), Epi f → Epi f.hom) :
    StrongEpiCategory (WideSubcategory P) where
  strongEpi_of_epi {X Y} f hf := by
    have : Epi f.hom := hepi f hf
    have : StrongEpi f.hom := strongEpi_of_epi _
    refine StrongEpi.mk' fun {A B} g hg u v sq ↦ ?_
    have : Mono g.hom := hmono g hg
    have hsq : CommSq u.hom f.hom g.hom v.hom := ⟨congrArg InducedWideCategory.Hom.hom sq.w⟩
    have hl : P hsq.lift :=
      P.of_postcomp (W' := monomorphisms C) hsq.lift g.hom inferInstance
        (by rw [hsq.fac_right]; exact v.property)
    exact ⟨⟨{
      l := ⟨hsq.lift, hl⟩
      fac_left := WideSubcategory.hom_ext _ hsq.fac_left
      fac_right := WideSubcategory.hom_ext _ hsq.fac_right }⟩⟩

/-- A multiplicative wide subcategory of a category with strong epi-mono factorizations admits
strong epi-mono factorizations when `P` cancels along arbitrary morphisms on the left and
monomorphisms on the right. -/
theorem hasStrongEpiMonoFactorisations_wideSubcategory {C : Type*} [Category* C]
    [HasStrongEpiMonoFactorisations C] (P : MorphismProperty C) [P.IsMultiplicative]
    [P.HasOfPrecompProperty ⊤] [P.HasOfPostcompProperty (monomorphisms C)]
    [StrongEpiCategory (WideSubcategory P)] :
    HasStrongEpiMonoFactorisations (WideSubcategory P) where
  has_fac {X Y} f := by
    obtain ⟨F⟩ := HasStrongEpiMonoFactorisations.has_fac f.hom
    have hm : P F.m := P.of_precomp (W' := ⊤) F.e F.m (by trivial) (by rw [F.fac]; exact f.property)
    have he : P F.e :=
      P.of_postcomp (W' := monomorphisms C) F.e F.m inferInstance (by rw [F.fac]; exact f.property)
    let m : (⟨F.I⟩ : WideSubcategory P) ⟶ Y := ⟨F.m, hm⟩
    let e : X ⟶ (⟨F.I⟩ : WideSubcategory P) := ⟨F.e, he⟩
    have hmMono : Mono m := (wideSubcategoryInclusion P).mono_of_mono_map (f := m) F.m_mono
    have heEpi : Epi e := (wideSubcategoryInclusion P).epi_of_epi_map (f := e) F.e_strong_epi.epi
    exact ⟨{
      I := ⟨F.I⟩
      m := m
      m_mono := hmMono
      e := e
      e_strong_epi := strongEpi_of_epi e
      fac := WideSubcategory.hom_ext _ F.fac }⟩

end CategoryTheory.MorphismProperty
