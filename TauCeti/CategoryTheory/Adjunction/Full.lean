/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Adjunctions with a full adjoint

For an adjunction `L ⊣ R`, composition with the unit gives a bijection on morphisms into
objects in the essential image of `R` as soon as `R` is full
(`CategoryTheory.Adjunction.unit_app_comp_bijective`). This extends
`CategoryTheory.unitCompPartialBijective` to right adjoints that need not be faithful. Dually,
precomposition with the counit gives a bijection on morphisms out of objects in the essential image
of `L` when `L` is full (`CategoryTheory.Adjunction.comp_counit_app_bijective`).

Consequently, two adjunctions whose full right adjoints have the same essential image have
uniquely isomorphic reflection functors `L₁ ⋙ R₁ ≅ L₂ ⋙ R₂` under `𝟭`
(`CategoryTheory.Adjunction.reflectionIsoOfEssImageEq`), and two adjunctions whose full left
adjoints have the same essential image have uniquely isomorphic coreflection functors
`R₁ ⋙ L₁ ≅ R₂ ⋙ L₂` over `𝟭` (`CategoryTheory.Adjunction.coreflectionIsoOfEssImageEq`).
-/

public section

namespace CategoryTheory.Adjunction

section Bijective

variable {C D : Type*} [Category* C] [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- If the right adjoint is full, every morphism into an object in its essential image factors
uniquely through the unit. -/
theorem unit_app_comp_bijective [R.Full] (X : D) {Y : D} (hY : R.essImage Y) :
    Function.Bijective fun g : R.obj (L.obj X) ⟶ Y ↦ adj.unit.app X ≫ g := by
  suffices h : R.essImage.isLocal (adj.unit.app X) from h Y hY
  rw [← R.isoClosure_eq_essImage, ObjectProperty.isoClosure_isLocal]
  rintro _ ⟨Z, rfl⟩
  -- After the surjection `R.map`, composition with the unit is the bijection of the adjunction.
  have h : (fun g : R.obj (L.obj X) ⟶ R.obj Z ↦ adj.unit.app X ≫ g) ∘ R.map =
      adj.homEquiv X Z := by
    ext f
    exact (adj.homEquiv_unit X Z f).symm
  have hb := (adj.homEquiv X Z).bijective
  rw [← h] at hb
  exact ⟨hb.1.of_comp_right R.map_surjective, hb.2.of_comp⟩

/-- If the left adjoint is full, every morphism out of an object in its essential image factors
uniquely through the counit. -/
theorem comp_counit_app_bijective [L.Full] (X : C) {Y : C} (hY : L.essImage Y) :
    Function.Bijective fun g : Y ⟶ L.obj (R.obj X) ↦ g ≫ adj.counit.app X := by
  suffices h : L.essImage.isColocal (adj.counit.app X) from h Y hY
  rw [← L.isoClosure_eq_essImage, ObjectProperty.isoClosure_isColocal]
  rintro _ ⟨Z, rfl⟩
  -- After the surjection `L.map`, precomposition with the counit is the inverse adjunction map.
  have h : (fun g : L.obj Z ⟶ L.obj (R.obj X) ↦ g ≫ adj.counit.app X) ∘ L.map =
      (adj.homEquiv Z X).symm := by
    ext f
    exact (adj.homEquiv_counit Z X f).symm
  have hb := (adj.homEquiv Z X).symm.bijective
  rw [← h] at hb
  exact ⟨hb.1.of_comp_right L.map_surjective, hb.2.of_comp⟩

end Bijective

section ReflectionIso

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {L₁ : D ⥤ C₁} {R₁ : C₁ ⥤ D} {L₂ : D ⥤ C₂} {R₂ : C₂ ⥤ D}

/-- **Uniqueness of reflection functors**: two adjunctions whose full right adjoints have the same
essential image induce a canonical natural isomorphism `L₁ ⋙ R₁ ≅ L₂ ⋙ R₂` under `𝟭`. -/
noncomputable def reflectionIsoOfEssImageEq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) : L₁ ⋙ R₁ ≅ L₂ ⋙ R₂ := by
  have h12 (X : D) : R₁.essImage (R₂.obj (L₂.obj X)) := h.symm ▸ R₂.obj_mem_essImage _
  have h21 (X : D) : R₂.essImage (R₁.obj (L₁.obj X)) := h ▸ R₁.obj_mem_essImage _
  let α (X : D) : R₁.obj (L₁.obj X) ⟶ R₂.obj (L₂.obj X) :=
    ((adj₁.unit_app_comp_bijective X (h12 X)).surjective (adj₂.unit.app X)).choose
  have hα (X : D) : adj₁.unit.app X ≫ α X = adj₂.unit.app X :=
    ((adj₁.unit_app_comp_bijective X (h12 X)).surjective (adj₂.unit.app X)).choose_spec
  let β (X : D) : R₂.obj (L₂.obj X) ⟶ R₁.obj (L₁.obj X) :=
    ((adj₂.unit_app_comp_bijective X (h21 X)).surjective (adj₁.unit.app X)).choose
  have hβ (X : D) : adj₂.unit.app X ≫ β X = adj₁.unit.app X :=
    ((adj₂.unit_app_comp_bijective X (h21 X)).surjective (adj₁.unit.app X)).choose_spec
  refine NatIso.ofComponents (fun X ↦
    { hom := α X, inv := β X
      hom_inv_id := (adj₁.unit_app_comp_bijective X (R₁.obj_mem_essImage _)).injective <| by
        simp only [← Category.assoc, hα, hβ, Category.comp_id]
      inv_hom_id := (adj₂.unit_app_comp_bijective X (R₂.obj_mem_essImage _)).injective <| by
        simp only [← Category.assoc, hβ, hα, Category.comp_id] }) fun {X Y} f ↦ ?_
  apply (adj₁.unit_app_comp_bijective X (h12 Y)).injective
  dsimp only
  have hn₁ := adj₁.unit.naturality f; have hn₂ := adj₂.unit.naturality f
  dsimp only [Functor.id_map] at hn₁ hn₂
  rw [← Category.assoc, ← hn₁, Category.assoc, hα, ← Category.assoc, hα, ← hn₂]

/-- The reflection comparison is compatible with the adjunction units on components. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_reflectionIsoOfEssImageEq_hom_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) (X : D) :
    adj₁.unit.app X ≫ (reflectionIsoOfEssImageEq adj₁ adj₂ h).hom.app X = adj₂.unit.app X :=
  ((adj₁.unit_app_comp_bijective X (h.symm ▸ R₂.obj_mem_essImage _)).surjective
    (adj₂.unit.app X)).choose_spec

/-- The reflection comparison is compatible with the adjunction units. -/
@[reassoc (attr := simp)]
theorem unit_comp_reflectionIsoOfEssImageEq_hom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) :
    adj₁.unit ≫ (reflectionIsoOfEssImageEq adj₁ adj₂ h).hom = adj₂.unit := by
  ext X; exact unit_app_comp_reflectionIsoOfEssImageEq_hom_app adj₁ adj₂ h X

/-- The inverse reflection comparison is compatible with the adjunction units on components. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_reflectionIsoOfEssImageEq_inv_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) (X : D) :
    adj₂.unit.app X ≫ (reflectionIsoOfEssImageEq adj₁ adj₂ h).inv.app X = adj₁.unit.app X := by
  rw [← unit_app_comp_reflectionIsoOfEssImageEq_hom_app adj₁ adj₂ h X, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

/-- Any natural transformation `L₁ ⋙ R₁ ⟶ L₂ ⋙ R₂` compatible with the adjunction units agrees
with `reflectionIsoOfEssImageEq`. -/
theorem eq_reflectionIsoOfEssImageEq_hom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) (τ : L₁ ⋙ R₁ ⟶ L₂ ⋙ R₂)
    (hτ : adj₁.unit ≫ τ = adj₂.unit) :
    τ = (reflectionIsoOfEssImageEq adj₁ adj₂ h).hom := by
  ext X
  exact (adj₁.unit_app_comp_bijective X (h.symm ▸ R₂.obj_mem_essImage _)).injective <|
    (NatTrans.congr_app hτ X).trans
      (unit_app_comp_reflectionIsoOfEssImageEq_hom_app adj₁ adj₂ h X).symm

/-- There is a unique isomorphism `L₁ ⋙ R₁ ≅ L₂ ⋙ R₂` compatible with the adjunction units. -/
theorem existsUnique_reflectionIso_unit_comp (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [R₁.Full] [R₂.Full] (h : R₁.essImage = R₂.essImage) :
    ∃! e : L₁ ⋙ R₁ ≅ L₂ ⋙ R₂, adj₁.unit ≫ e.hom = adj₂.unit :=
  ⟨reflectionIsoOfEssImageEq adj₁ adj₂ h, unit_comp_reflectionIsoOfEssImageEq_hom adj₁ adj₂ h,
    fun e he ↦ Iso.ext (eq_reflectionIsoOfEssImageEq_hom adj₁ adj₂ h e.hom he)⟩

/-- Comparing a reflection functor with itself gives the identity isomorphism. -/
@[simp]
theorem reflectionIsoOfEssImageEq_refl (adj₁ : L₁ ⊣ R₁) [R₁.Full] :
    reflectionIsoOfEssImageEq adj₁ adj₁ rfl = Iso.refl _ :=
  (Iso.ext (eq_reflectionIsoOfEssImageEq_hom adj₁ adj₁ rfl (𝟙 _) (Category.comp_id _))).symm

end ReflectionIso

section CoreflectionIso

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {L₁ : C₁ ⥤ D} {R₁ : D ⥤ C₁} {L₂ : C₂ ⥤ D} {R₂ : D ⥤ C₂}

/-- **Uniqueness of coreflection functors**: two adjunctions whose full left adjoints have the same
essential image induce a canonical natural isomorphism `R₁ ⋙ L₁ ≅ R₂ ⋙ L₂` over `𝟭`. -/
noncomputable def coreflectionIsoOfEssImageEq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) : R₁ ⋙ L₁ ≅ R₂ ⋙ L₂ := by
  have h12 (X : D) : L₁.essImage (L₂.obj (R₂.obj X)) := h.symm ▸ L₂.obj_mem_essImage _
  have h21 (X : D) : L₂.essImage (L₁.obj (R₁.obj X)) := h ▸ L₁.obj_mem_essImage _
  let α (X : D) : L₁.obj (R₁.obj X) ⟶ L₂.obj (R₂.obj X) :=
    ((adj₂.comp_counit_app_bijective X (h21 X)).surjective (adj₁.counit.app X)).choose
  have hα (X : D) : α X ≫ adj₂.counit.app X = adj₁.counit.app X :=
    ((adj₂.comp_counit_app_bijective X (h21 X)).surjective (adj₁.counit.app X)).choose_spec
  let β (X : D) : L₂.obj (R₂.obj X) ⟶ L₁.obj (R₁.obj X) :=
    ((adj₁.comp_counit_app_bijective X (h12 X)).surjective (adj₂.counit.app X)).choose
  have hβ (X : D) : β X ≫ adj₁.counit.app X = adj₂.counit.app X :=
    ((adj₁.comp_counit_app_bijective X (h12 X)).surjective (adj₂.counit.app X)).choose_spec
  refine NatIso.ofComponents (fun X ↦
    { hom := α X, inv := β X
      hom_inv_id := (adj₁.comp_counit_app_bijective X (L₁.obj_mem_essImage _)).injective <| by
        simp only [Functor.comp_obj, Category.assoc, hβ, hα, Category.id_comp]
      inv_hom_id := (adj₂.comp_counit_app_bijective X (L₂.obj_mem_essImage _)).injective <| by
        simp only [Functor.comp_obj, Category.assoc, hα, hβ, Category.id_comp] }) fun {X Y} f ↦ ?_
  apply (adj₂.comp_counit_app_bijective Y (h21 X)).injective
  dsimp only
  have hn₁ := adj₁.counit.naturality f; have hn₂ := adj₂.counit.naturality f
  dsimp only [Functor.id_map] at hn₁ hn₂
  rw [Category.assoc, hα, hn₁, Category.assoc, hn₂, reassoc_of% hα]

/-- The coreflection comparison is compatible with the adjunction counits on components. -/
@[reassoc (attr := simp)]
theorem coreflectionIsoOfEssImageEq_hom_app_comp_counit_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) (X : D) :
    (coreflectionIsoOfEssImageEq adj₁ adj₂ h).hom.app X ≫ adj₂.counit.app X =
      adj₁.counit.app X :=
  ((adj₂.comp_counit_app_bijective X (h ▸ L₁.obj_mem_essImage _)).surjective
    (adj₁.counit.app X)).choose_spec

/-- The coreflection comparison is compatible with the adjunction counits. -/
@[reassoc (attr := simp)]
theorem coreflectionIsoOfEssImageEq_hom_comp_counit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) :
    (coreflectionIsoOfEssImageEq adj₁ adj₂ h).hom ≫ adj₂.counit = adj₁.counit := by
  ext X; exact coreflectionIsoOfEssImageEq_hom_app_comp_counit_app adj₁ adj₂ h X

/-- The inverse coreflection comparison is compatible with the adjunction counits on components. -/
@[reassoc (attr := simp)]
theorem coreflectionIsoOfEssImageEq_inv_app_comp_counit_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) (X : D) :
    (coreflectionIsoOfEssImageEq adj₁ adj₂ h).inv.app X ≫ adj₁.counit.app X =
      adj₂.counit.app X := by
  rw [← coreflectionIsoOfEssImageEq_hom_app_comp_counit_app adj₁ adj₂ h X,
    Iso.inv_hom_id_app_assoc]

/-- Any natural transformation `R₁ ⋙ L₁ ⟶ R₂ ⋙ L₂` compatible with the adjunction counits agrees
with `coreflectionIsoOfEssImageEq`. -/
theorem eq_coreflectionIsoOfEssImageEq_hom (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) (τ : R₁ ⋙ L₁ ⟶ R₂ ⋙ L₂)
    (hτ : τ ≫ adj₂.counit = adj₁.counit) :
    τ = (coreflectionIsoOfEssImageEq adj₁ adj₂ h).hom := by
  ext X
  exact (adj₂.comp_counit_app_bijective X (h ▸ L₁.obj_mem_essImage _)).injective <|
    (NatTrans.congr_app hτ X).trans
      (coreflectionIsoOfEssImageEq_hom_app_comp_counit_app adj₁ adj₂ h X).symm

/-- There is a unique isomorphism `R₁ ⋙ L₁ ≅ R₂ ⋙ L₂` compatible with the adjunction counits. -/
theorem existsUnique_coreflectionIso_comp_counit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [L₁.Full] [L₂.Full] (h : L₁.essImage = L₂.essImage) :
    ∃! e : R₁ ⋙ L₁ ≅ R₂ ⋙ L₂, e.hom ≫ adj₂.counit = adj₁.counit :=
  ⟨coreflectionIsoOfEssImageEq adj₁ adj₂ h, coreflectionIsoOfEssImageEq_hom_comp_counit adj₁ adj₂ h,
    fun e he ↦ Iso.ext (eq_coreflectionIsoOfEssImageEq_hom adj₁ adj₂ h e.hom he)⟩

/-- Comparing a coreflection functor with itself gives the identity isomorphism. -/
@[simp]
theorem coreflectionIsoOfEssImageEq_refl (adj₁ : L₁ ⊣ R₁) [L₁.Full] :
    coreflectionIsoOfEssImageEq adj₁ adj₁ rfl = Iso.refl _ :=
  (Iso.ext (eq_coreflectionIsoOfEssImageEq_hom adj₁ adj₁ rfl (𝟙 _) (Category.id_comp _))).symm

end CoreflectionIso

end CategoryTheory.Adjunction
