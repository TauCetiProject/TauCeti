/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Units for tensor enriched categories

The singleton enriched category has the tensor unit as its hom object. The left and right
unitors of the base give enriched comparisons with a tensor factor equal to this singleton.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 1.3, pages 10–11.
* S. Eilenberg and G. M. Kelly, *Closed Categories* (1966), Chapter III, Section 3, page 519,
  the unit comparisons preceding Proposition 3.4.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace TauCeti

/-- The object type of the unit enriched category, kept separate from general singleton types. -/
inductive EnrichedTensorUnit
  /-- The unique object of the unit enriched category. -/
  | unit

/-- The unit enriched category has only one object. -/
instance : Subsingleton EnrichedTensorUnit where
  allEq x y := by cases x; cases y; rfl

universe v u u₁

section Unit

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The unit enriched category has hom object the tensor unit and composition its left unitor. -/
instance unitEnrichedCategory : EnrichedCategory V EnrichedTensorUnit where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 (𝟙_ V)
  comp _ _ _ := (λ_ (𝟙_ V)).hom
  id_comp _ _ := by simp
  comp_id _ _ := by monoidal
  assoc _ _ _ _ := by monoidal

/-- Every hom object of the unit enriched category is the tensor unit. -/
lemma eHom_enrichedTensorUnit (x y : EnrichedTensorUnit) : (x ⟶[V] y) = 𝟙_ V :=
  rfl

/-- The enriched identity of the unique object is the identity of the tensor unit. -/
lemma eId_enrichedTensorUnit (x : EnrichedTensorUnit) : eId V x = 𝟙 (𝟙_ V) :=
  rfl

/-- Composition in the unit enriched category is the base unit's left unitor. -/
lemma eComp_enrichedTensorUnit (x y z : EnrichedTensorUnit) :
    eComp V x y z = (λ_ (𝟙_ V)).hom :=
  rfl

end Unit

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  (C : Type u₁) [EnrichedCategory V C]

/-- Delete the singleton left tensor factor using the base left unitor on entire hom objects. -/
def enrichedTensorLeftUnitor : EnrichedFunctor V (EnrichedTensorUnit × C) C where
  obj X := X.2
  map X Y := (λ_ (X.2 ⟶[V] Y.2)).hom
  map_id X := by
    rw [eId_tensor_eq, Category.assoc]
    change (λ_ (𝟙_ V)).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ eId V X.2) ≫
      (λ_ (X.2 ⟶[V] X.2)).hom = eId V X.2
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  map_comp X Y Z := by
    rw [eComp_tensor_eq, Category.assoc]
    change tensorμ (𝟙_ V) (X.2 ⟶[V] Y.2) (𝟙_ V) (Y.2 ⟶[V] Z.2) ≫
      ((λ_ (𝟙_ V)).hom ⊗ₘ eComp V X.2 Y.2 Z.2) ≫ (λ_ (X.2 ⟶[V] Z.2)).hom =
      ((λ_ (X.2 ⟶[V] Y.2)).hom ⊗ₘ (λ_ (Y.2 ⟶[V] Z.2)).hom) ≫
        eComp V X.2 Y.2 Z.2
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality,
      ← leftUnitor_monoidal_assoc]

/-- Delete the singleton right tensor factor using the base right unitor on entire hom objects. -/
def enrichedTensorRightUnitor : EnrichedFunctor V (C × EnrichedTensorUnit) C where
  obj X := X.1
  map X Y := (ρ_ (X.1 ⟶[V] Y.1)).hom
  map_id X := by
    rw [eId_tensor_eq, Category.assoc]
    change (λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ 𝟙 (𝟙_ V)) ≫
      (ρ_ (X.1 ⟶[V] X.1)).hom = eId V X.1
    rw [tensorHom_id, rightUnitor_naturality, unitors_inv_equal,
      Iso.inv_hom_id_assoc]
  map_comp X Y Z := by
    rw [eComp_tensor_eq, Category.assoc]
    change tensorμ (X.1 ⟶[V] Y.1) (𝟙_ V) (Y.1 ⟶[V] Z.1) (𝟙_ V) ≫
      (eComp V X.1 Y.1 Z.1 ⊗ₘ (λ_ (𝟙_ V)).hom) ≫ (ρ_ (X.1 ⟶[V] Z.1)).hom =
      ((ρ_ (X.1 ⟶[V] Y.1)).hom ⊗ₘ (ρ_ (Y.1 ⟶[V] Z.1)).hom) ≫
        eComp V X.1 Y.1 Z.1
    rw [tensorHom_def', Category.assoc, rightUnitor_naturality,
      ← rightUnitor_monoidal_assoc]

/-- Insert the singleton left factor using the inverse base left unitor on entire hom objects. -/
def enrichedTensorLeftUnitorInverse : EnrichedFunctor V C (EnrichedTensorUnit × C) where
  obj X := (EnrichedTensorUnit.unit, X)
  map X Y := (λ_ (X ⟶[V] Y)).inv
  map_id X := by
    rw [← cancel_mono (λ_ (X ⟶[V] X)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ((enrichedTensorLeftUnitor V C).map_id (EnrichedTensorUnit.unit, X)).symm
  map_comp X Y Z := by
    rw [← cancel_mono (λ_ (X ⟶[V] Z)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h := (enrichedTensorLeftUnitor V C).map_comp
      (EnrichedTensorUnit.unit, X) (EnrichedTensorUnit.unit, Y) (EnrichedTensorUnit.unit, Z)
    change eComp V (EnrichedTensorUnit.unit, X) (EnrichedTensorUnit.unit, Y)
      (EnrichedTensorUnit.unit, Z) ≫ (λ_ (X ⟶[V] Z)).hom =
      ((λ_ (X ⟶[V] Y)).hom ⊗ₘ (λ_ (Y ⟶[V] Z)).hom) ≫ eComp V X Y Z at h
    rw [h]
    simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]

/-- Insert the singleton right factor using the inverse base right unitor on entire hom objects. -/
def enrichedTensorRightUnitorInverse : EnrichedFunctor V C (C × EnrichedTensorUnit) where
  obj X := (X, EnrichedTensorUnit.unit)
  map X Y := (ρ_ (X ⟶[V] Y)).inv
  map_id X := by
    rw [← cancel_mono (ρ_ (X ⟶[V] X)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ((enrichedTensorRightUnitor V C).map_id (X, EnrichedTensorUnit.unit)).symm
  map_comp X Y Z := by
    rw [← cancel_mono (ρ_ (X ⟶[V] Z)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h := (enrichedTensorRightUnitor V C).map_comp
      (X, EnrichedTensorUnit.unit) (Y, EnrichedTensorUnit.unit) (Z, EnrichedTensorUnit.unit)
    change eComp V (X, EnrichedTensorUnit.unit) (Y, EnrichedTensorUnit.unit)
      (Z, EnrichedTensorUnit.unit) ≫ (ρ_ (X ⟶[V] Z)).hom =
      ((ρ_ (X ⟶[V] Y)).hom ⊗ₘ (ρ_ (Y ⟶[V] Z)).hom) ≫ eComp V X Y Z at h
    rw [h]
    simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]

variable {C}

/-- The left comparison deletes the singleton coordinate. -/
@[simp]
lemma enrichedTensorLeftUnitor_obj (X : EnrichedTensorUnit × C) :
    (enrichedTensorLeftUnitor V C).obj X = X.2 :=
  rfl

/-- The right comparison deletes the singleton coordinate. -/
@[simp]
lemma enrichedTensorRightUnitor_obj (X : C × EnrichedTensorUnit) :
    (enrichedTensorRightUnitor V C).obj X = X.1 :=
  rfl

/-- The inverse left comparison inserts the singleton coordinate. -/
@[simp]
lemma enrichedTensorLeftUnitorInverse_obj (X : C) :
    (enrichedTensorLeftUnitorInverse V C).obj X = (EnrichedTensorUnit.unit, X) :=
  rfl

/-- The inverse right comparison inserts the singleton coordinate. -/
@[simp]
lemma enrichedTensorRightUnitorInverse_obj (X : C) :
    (enrichedTensorRightUnitorInverse V C).obj X = (X, EnrichedTensorUnit.unit) :=
  rfl

/-- The left comparison is the base left unitor on the entire hom object. -/
@[simp]
lemma enrichedTensorLeftUnitor_map (X Y : EnrichedTensorUnit × C) :
    (enrichedTensorLeftUnitor V C).map X Y = (λ_ (X.2 ⟶[V] Y.2)).hom :=
  rfl

/-- The right comparison is the base right unitor on the entire hom object. -/
@[simp]
lemma enrichedTensorRightUnitor_map (X Y : C × EnrichedTensorUnit) :
    (enrichedTensorRightUnitor V C).map X Y = (ρ_ (X.1 ⟶[V] Y.1)).hom :=
  rfl

/-- The inverse left comparison is the inverse base left unitor on the entire hom object. -/
@[simp]
lemma enrichedTensorLeftUnitorInverse_map (X Y : C) :
    (enrichedTensorLeftUnitorInverse V C).map X Y = (λ_ (X ⟶[V] Y)).inv :=
  rfl

/-- The inverse right comparison is the inverse base right unitor on the entire hom object. -/
@[simp]
lemma enrichedTensorRightUnitorInverse_map (X Y : C) :
    (enrichedTensorRightUnitorInverse V C).map X Y = (ρ_ (X ⟶[V] Y)).inv :=
  rfl

/-- Inserting and deleting the left unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorLeftUnitorInverse_comp :
    (enrichedTensorLeftUnitorInverse V C).comp V (enrichedTensorLeftUnitor V C) =
      EnrichedFunctor.id V C := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((enrichedTensorLeftUnitorInverse V C).map X Y ≫
      (enrichedTensorLeftUnitor V C).map _ _) ≫ eqToHom (rfl) = 𝟙 _
  simp

/-- Inserting and deleting the right unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorRightUnitorInverse_comp :
    (enrichedTensorRightUnitorInverse V C).comp V (enrichedTensorRightUnitor V C) =
      EnrichedFunctor.id V C := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((enrichedTensorRightUnitorInverse V C).map X Y ≫
      (enrichedTensorRightUnitor V C).map _ _) ≫ eqToHom (rfl) = 𝟙 _
  simp

/-- Deleting and inserting the left unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorLeftUnitor_comp_inverse :
    (enrichedTensorLeftUnitor V C).comp V (enrichedTensorLeftUnitorInverse V C) =
      EnrichedFunctor.id V (EnrichedTensorUnit × C) := by
  refine EnrichedFunctor.ext V (fun X ↦ Prod.ext (Subsingleton.elim _ _) rfl) fun X Y ↦ ?_
  obtain ⟨⟨⟩, X⟩ := X
  obtain ⟨⟨⟩, Y⟩ := Y
  change ((λ_ (X ⟶[V] Y)).hom ≫ (λ_ (X ⟶[V] Y)).inv) ≫ eqToHom (rfl) = 𝟙 _
  simp

/-- Deleting and inserting the right unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorRightUnitor_comp_inverse :
    (enrichedTensorRightUnitor V C).comp V (enrichedTensorRightUnitorInverse V C) =
      EnrichedFunctor.id V (C × EnrichedTensorUnit) := by
  refine EnrichedFunctor.ext V (fun X ↦ Prod.ext rfl (Subsingleton.elim _ _)) fun X Y ↦ ?_
  obtain ⟨X, ⟨⟩⟩ := X
  obtain ⟨Y, ⟨⟩⟩ := Y
  change ((ρ_ (X ⟶[V] Y)).hom ≫ (ρ_ (X ⟶[V] Y)).inv) ≫ eqToHom (rfl) = 𝟙 _
  simp

end TauCeti
