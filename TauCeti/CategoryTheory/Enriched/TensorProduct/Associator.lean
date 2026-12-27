/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Reassociation of tensor enriched categories

The base associator gives an enriched functor from `(C × D) × E` to `C × (D × E)`.
Its inverse uses the inverse base associator. Both composites are identity enriched functors.
These comparisons act on entire hom objects over an arbitrary braided monoidal base.

## References

* S. Eilenberg and G. M. Kelly, *Closed Categories* (1966), Chapter III, Section 3, page 519,
  the associator preceding Proposition 3.4.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 1.4, page 12.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u u₁ u₂ u₃

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D]
  (E : Type u₃) [EnrichedCategory V E]

/-- Reassociate the tensor product of three enriched categories using the base associator. -/
def enrichedTensorAssociator : EnrichedFunctor V ((C × D) × E) (C × (D × E)) where
  obj X := (X.1.1, (X.1.2, X.2))
  map X Y := (α_ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)).hom
  map_id X := by
    simp only [eId_tensor_eq]
    rw [← Category.id_comp (eId V X.2), ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [associator_naturality]
    monoidal
  map_comp X Y Z := by
    simp only [eComp_tensor_eq, eHom_tensor_eq]
    rw [← Category.id_comp (eComp V X.2 Y.2 Z.2), ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [associator_naturality]
    simp only [tensorHom_id]
    rw [associator_monoidal_assoc]
    simp only [Category.id_comp, whiskerLeft_comp_tensorHom]

variable {C D E}

/-- The forward comparison acts on objects by pair reassociation. -/
@[simp]
lemma enrichedTensorAssociator_obj (X : (C × D) × E) :
    (enrichedTensorAssociator V C D E).obj X = (X.1.1, (X.1.2, X.2)) :=
  rfl

/-- The forward comparison acts on the entire hom object by the base associator. -/
@[simp]
lemma enrichedTensorAssociator_map (X Y : (C × D) × E) :
    (enrichedTensorAssociator V C D E).map X Y =
      (α_ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)).hom :=
  rfl

variable (C D E)

/-- Inverse reassociation using the inverse base associator on entire hom objects. -/
def enrichedTensorAssociatorInverse : EnrichedFunctor V (C × (D × E)) ((C × D) × E) where
  obj X := ((X.1, X.2.1), X.2.2)
  map X Y := (α_ (X.1 ⟶[V] Y.1) (X.2.1 ⟶[V] Y.2.1) (X.2.2 ⟶[V] Y.2.2)).inv
  map_id X := by
    rw [← cancel_mono (α_ (X.1 ⟶[V] X.1) (X.2.1 ⟶[V] X.2.1)
      (X.2.2 ⟶[V] X.2.2)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ((enrichedTensorAssociator V C D E).map_id ((X.1, X.2.1), X.2.2)).symm
  map_comp X Y Z := by
    rw [← cancel_mono (α_ (X.1 ⟶[V] Z.1) (X.2.1 ⟶[V] Z.2.1)
      (X.2.2 ⟶[V] Z.2.2)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h := (enrichedTensorAssociator V C D E).map_comp
      ((X.1, X.2.1), X.2.2) ((Y.1, Y.2.1), Y.2.2) ((Z.1, Z.2.1), Z.2.2)
    change eComp V ((X.1, X.2.1), X.2.2) ((Y.1, Y.2.1), Y.2.2)
      ((Z.1, Z.2.1), Z.2.2) ≫
      (α_ (X.1 ⟶[V] Z.1) (X.2.1 ⟶[V] Z.2.1) (X.2.2 ⟶[V] Z.2.2)).hom =
      ((α_ (X.1 ⟶[V] Y.1) (X.2.1 ⟶[V] Y.2.1) (X.2.2 ⟶[V] Y.2.2)).hom ⊗ₘ
      (α_ (Y.1 ⟶[V] Z.1) (Y.2.1 ⟶[V] Z.2.1) (Y.2.2 ⟶[V] Z.2.2)).hom) ≫
      eComp V X Y Z at h
    rw [h]
    simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]

variable {C D E}

/-- The inverse comparison acts on objects by inverse pair reassociation. -/
@[simp]
lemma enrichedTensorAssociatorInverse_obj (X : C × (D × E)) :
    (enrichedTensorAssociatorInverse V C D E).obj X = ((X.1, X.2.1), X.2.2) :=
  rfl

/-- The inverse comparison acts on the entire hom object by the inverse base associator. -/
@[simp]
lemma enrichedTensorAssociatorInverse_map (X Y : C × (D × E)) :
    (enrichedTensorAssociatorInverse V C D E).map X Y =
      (α_ (X.1 ⟶[V] Y.1) (X.2.1 ⟶[V] Y.2.1) (X.2.2 ⟶[V] Y.2.2)).inv :=
  rfl

/-- Inverse reassociation followed by forward reassociation is the identity enriched functor. -/
@[simp]
lemma enrichedTensorAssociatorInverse_comp :
    (enrichedTensorAssociatorInverse V C D E).comp V (enrichedTensorAssociator V C D E) =
      EnrichedFunctor.id V (C × (D × E)) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((enrichedTensorAssociatorInverse V C D E).map X Y ≫
      (enrichedTensorAssociator V C D E).map _ _) ≫ eqToHom _ = 𝟙 _
  simp

/-- Forward reassociation followed by inverse reassociation is the identity enriched functor. -/
@[simp]
lemma enrichedTensorAssociator_comp_inverse :
    (enrichedTensorAssociator V C D E).comp V (enrichedTensorAssociatorInverse V C D E) =
      EnrichedFunctor.id V ((C × D) × E) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  change ((enrichedTensorAssociator V C D E).map X Y ≫
      (enrichedTensorAssociatorInverse V C D E).map _ _) ≫ eqToHom _ = 𝟙 _
  simp

end TauCeti
