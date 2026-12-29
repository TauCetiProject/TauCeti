/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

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
@[simp]
lemma eHom_enrichedTensorUnit (x y : EnrichedTensorUnit) : (x ⟶[V] y) = 𝟙_ V :=
  rfl

/-- The enriched identity of the unique object is the identity of the tensor unit. -/
@[simp]
lemma eId_enrichedTensorUnit (x : EnrichedTensorUnit) : eId V x = 𝟙 (𝟙_ V) :=
  rfl

/-- Composition in the unit enriched category is the base unit's left unitor. -/
@[simp]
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
    rw [eId_tensor_eq, eId_enrichedTensorUnit, Category.assoc, id_tensorHom,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  map_comp X Y Z := by
    have h := leftUnitor_whiskerRight_comp_whiskerLeft_leftUnitor_comp (eComp V X.2 Y.2 Z.2)
    rw [← tensorHom_def_assoc] at h
    rw [eComp_tensor_eq, eComp_enrichedTensorUnit, Category.assoc]
    -- The singleton factor's hom objects `X.1 ⟶[V] Y.1` are `𝟙_ V` by definition
    -- (`eHom_enrichedTensorUnit`), so this is `h` read backwards.
    exact h.symm

/-- Delete the singleton right tensor factor using the base right unitor on entire hom objects. -/
def enrichedTensorRightUnitor : EnrichedFunctor V (C × EnrichedTensorUnit) C where
  obj X := X.1
  map X Y := (ρ_ (X.1 ⟶[V] Y.1)).hom
  map_id X := by
    rw [eId_tensor_eq, eId_enrichedTensorUnit, Category.assoc, tensorHom_id,
      rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  map_comp X Y Z := by
    have h := rightUnitor_whiskerRight_comp_whiskerLeft_rightUnitor_comp (eComp V X.1 Y.1 Z.1)
    rw [← tensorHom_def_assoc] at h
    rw [eComp_tensor_eq, eComp_enrichedTensorUnit, Category.assoc]
    -- The singleton factor's hom objects `X.2 ⟶[V] Y.2` are `𝟙_ V` by definition
    -- (`eHom_enrichedTensorUnit`), so this is `h` read backwards.
    exact h.symm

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

/-- The left comparison is invertible on every hom object. -/
instance (X Y : EnrichedTensorUnit × C) : IsIso ((enrichedTensorLeftUnitor V C).map X Y) :=
  (λ_ (X.2 ⟶[V] Y.2)).isIso_hom

/-- The right comparison is invertible on every hom object. -/
instance (X Y : C × EnrichedTensorUnit) : IsIso ((enrichedTensorRightUnitor V C).map X Y) :=
  (ρ_ (X.1 ⟶[V] Y.1)).isIso_hom

variable (C)

/-- Insert the singleton left factor using the inverse base left unitor on entire hom objects: the
lift of the identity of `C` along `TauCeti.enrichedTensorLeftUnitor`, which is invertible on every
hom object, with these prescribed hom maps. -/
def enrichedTensorLeftUnitorInverse : EnrichedFunctor V C (EnrichedTensorUnit × C) :=
  (enrichedTensorLeftUnitor V C).liftOfMap (EnrichedFunctor.id V C)
    (fun X ↦ (EnrichedTensorUnit.unit, X)) (fun _ ↦ rfl) (fun X Y ↦ (λ_ (X ⟶[V] Y)).inv)
    -- The transport is along the reflexive equation `obj (unit, X) = X`.
    fun X Y ↦ (by simp : (λ_ (X ⟶[V] Y)).inv ≫ (λ_ (X ⟶[V] Y)).hom = 𝟙 _ ≫ eqToHom rfl)

/-- Insert the singleton right factor using the inverse base right unitor on entire hom objects:
the lift of the identity of `C` along `TauCeti.enrichedTensorRightUnitor`, which is invertible on
every hom object, with these prescribed hom maps. -/
def enrichedTensorRightUnitorInverse : EnrichedFunctor V C (C × EnrichedTensorUnit) :=
  (enrichedTensorRightUnitor V C).liftOfMap (EnrichedFunctor.id V C)
    (fun X ↦ (X, EnrichedTensorUnit.unit)) (fun _ ↦ rfl) (fun X Y ↦ (ρ_ (X ⟶[V] Y)).inv)
    -- The transport is along the reflexive equation `obj (X, unit) = X`.
    fun X Y ↦ (by simp : (ρ_ (X ⟶[V] Y)).inv ≫ (ρ_ (X ⟶[V] Y)).hom = 𝟙 _ ≫ eqToHom rfl)

variable {C}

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
      EnrichedFunctor.id V C :=
  EnrichedFunctor.liftOfMap_comp _ _ _ _ _ _

/-- Inserting and deleting the right unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorRightUnitorInverse_comp :
    (enrichedTensorRightUnitorInverse V C).comp V (enrichedTensorRightUnitor V C) =
      EnrichedFunctor.id V C :=
  EnrichedFunctor.liftOfMap_comp _ _ _ _ _ _

/-- Deleting and inserting the left unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorLeftUnitor_comp_inverse :
    (enrichedTensorLeftUnitor V C).comp V (enrichedTensorLeftUnitorInverse V C) =
      EnrichedFunctor.id V (EnrichedTensorUnit × C) := by
  refine EnrichedFunctor.ext V (fun X ↦ Prod.ext (Subsingleton.elim _ _) rfl) fun X Y ↦ ?_
  obtain ⟨⟨⟩, X⟩ := X
  obtain ⟨⟨⟩, Y⟩ := Y
  -- After these rewrites, only the transport along the reflexive object equation of `ext`
  -- remains.
  simp only [EnrichedFunctor.comp_map, enrichedTensorLeftUnitor_obj,
    enrichedTensorLeftUnitorInverse_obj, enrichedTensorLeftUnitor_map,
    enrichedTensorLeftUnitorInverse_map, Iso.hom_inv_id, EnrichedFunctor.id_map]
  exact (by simp : 𝟙 ((EnrichedTensorUnit.unit, X) ⟶[V]
    (EnrichedTensorUnit.unit, Y)) ≫ eqToHom rfl = 𝟙 _)

/-- Deleting and inserting the right unit gives the identity enriched functor. -/
@[simp]
lemma enrichedTensorRightUnitor_comp_inverse :
    (enrichedTensorRightUnitor V C).comp V (enrichedTensorRightUnitorInverse V C) =
      EnrichedFunctor.id V (C × EnrichedTensorUnit) := by
  refine EnrichedFunctor.ext V (fun X ↦ Prod.ext rfl (Subsingleton.elim _ _)) fun X Y ↦ ?_
  obtain ⟨X, ⟨⟩⟩ := X
  obtain ⟨Y, ⟨⟩⟩ := Y
  -- After these rewrites, only the transport along the reflexive object equation of `ext`
  -- remains.
  simp only [EnrichedFunctor.comp_map, enrichedTensorRightUnitor_obj,
    enrichedTensorRightUnitorInverse_obj, enrichedTensorRightUnitor_map,
    enrichedTensorRightUnitorInverse_map, Iso.hom_inv_id, EnrichedFunctor.id_map]
  exact (by simp : 𝟙 ((X, EnrichedTensorUnit.unit) ⟶[V]
    (Y, EnrichedTensorUnit.unit)) ≫ eqToHom rfl = 𝟙 _)

end TauCeti
