/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Enriched.EnrichedCat
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# Reassociation of tensor enriched categories

The base associator gives an enriched functor from `(C × D) × E` to `C × (D × E)`.
Its inverse is the lift of the identity along it (`CategoryTheory.EnrichedFunctor.lift`), which
acts on hom objects by the inverse base associator. Both composites are identity enriched
functors. These comparisons act on entire hom objects over an arbitrary braided monoidal base.

Precomposing with these reassociations puts enriched functors out of `(C × D) × E` and out of
`C × (D × E)` on a common source. For instance, the two iterated horizontal compositions of three
composable hom categories, `(x ∘ y) ∘ z` and `x ∘ (y ∘ z)`, can then be compared as enriched
functors on whole hom objects.

The two preservation proofs of the forward functor are the many-object analogues of
`CategoryTheory.MonObj.one_associator` and `CategoryTheory.MonObj.mul_associator`, which show
that the associator of three monoid objects is a monoid morphism.

## References

* S. Eilenberg and G. M. Kelly, *Closed Categories* (1966), Chapter III, Section 3, page 519,
  the associator preceding Proposition 3.4.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 1.4, page 12.
* S. Forcey, *Enrichment as categorical delooping I: enrichment over iterated monoidal
  categories*, arXiv:math/0304026v3, Section 5, proof of Theorem 1, pages 37–39 (the associator
  of products of enriched categories is an enriched functor whose hom components are the base
  associator), with the braided case in Example 1, page 30.
-/

public section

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
    simp only [eId_tensor_eq, Category.assoc, ← whiskerRight_comp_tensorHom]
    rw [associator_naturality]
    monoidal
  map_comp X Y Z := by
    have h := associator_whiskerRight_comp_whiskerLeft_associator_comp_tensorμ
      (eComp V X.1.1 Y.1.1 Z.1.1) (eComp V X.1.2 Y.1.2 Z.1.2) (eComp V X.2 Y.2 Z.2)
    rw [← tensorHom_def_assoc] at h
    simp only [eComp_tensor_eq, eHom_tensor_eq, Category.assoc] at h ⊢
    exact h.symm

variable {C D E}

/-- The forward comparison acts on objects by pair reassociation. -/
@[simp]
lemma enrichedTensorAssociator_obj (X : (C × D) × E) :
    (enrichedTensorAssociator V C D E).obj X = (X.1.1, (X.1.2, X.2)) :=
  (rfl)

/-- The forward comparison acts on the entire hom object by the base associator, followed by the
identification of its target given by `TauCeti.enrichedTensorAssociator_obj`. -/
@[simp]
lemma enrichedTensorAssociator_map (X Y : (C × D) × E) :
    (enrichedTensorAssociator V C D E).map X Y =
      (α_ (X.1.1 ⟶[V] Y.1.1) (X.1.2 ⟶[V] Y.1.2) (X.2 ⟶[V] Y.2)).hom ≫
        eqToHom (by rw [enrichedTensorAssociator_obj, enrichedTensorAssociator_obj]; rfl) :=
  -- Inside this module the object map unfolds, so the transport has equal endpoints and is the
  -- identity by definition.
  (Category.comp_id _).symm

instance (X Y : (C × D) × E) : IsIso ((enrichedTensorAssociator V C D E).map X Y) := by
  rw [enrichedTensorAssociator_map]
  infer_instance

variable (C D E)

/-- Inverse reassociation: the lift of the identity of `C × (D × E)` along the forward
reassociation, with inverse pair reassociation as object map. -/
noncomputable def enrichedTensorAssociatorInverse :
    EnrichedFunctor V (C × (D × E)) ((C × D) × E) :=
  EnrichedFunctor.lift (enrichedTensorAssociator V C D E) (EnrichedFunctor.id V (C × (D × E)))
    (fun X ↦ ((X.1, X.2.1), X.2.2)) fun X ↦ by
      rw [enrichedTensorAssociator_obj, EnrichedFunctor.id_obj]

variable {C D E}

/-- The inverse comparison acts on objects by inverse pair reassociation. -/
@[simp]
lemma enrichedTensorAssociatorInverse_obj (X : C × (D × E)) :
    (enrichedTensorAssociatorInverse V C D E).obj X = ((X.1, X.2.1), X.2.2) :=
  EnrichedFunctor.lift_obj _ _ _ _ X

/-- The inverse comparison acts on the entire hom object by the inverse base associator, followed
by the identification of its target given by `TauCeti.enrichedTensorAssociatorInverse_obj`. -/
@[simp]
lemma enrichedTensorAssociatorInverse_map (X Y : C × (D × E)) :
    (enrichedTensorAssociatorInverse V C D E).map X Y =
      (α_ (X.1 ⟶[V] Y.1) (X.2.1 ⟶[V] Y.2.1) (X.2.2 ⟶[V] Y.2.2)).inv ≫
        eqToHom (by
          rw [enrichedTensorAssociatorInverse_obj, enrichedTensorAssociatorInverse_obj]; rfl) := by
  unfold enrichedTensorAssociatorInverse
  rw [EnrichedFunctor.lift_map, EnrichedFunctor.id_map]
  simp only [enrichedTensorAssociator_map, IsIso.inv_comp, inv_eqToHom, IsIso.Iso.inv_hom]
  -- The identity from `EnrichedFunctor.id_map` and the `eqToHom` endpoints produced by `lift_map`
  -- are typed by `(EnrichedFunctor.id V _).obj` and by the lifted object map. These agree with the
  -- reassociated hom objects only after unfolding `EnrichedFunctor.id` and the tensor enrichment,
  -- so `Category.id_comp` and `eqToHom_refl` apply up to that unfolding (`erw`), and the two
  -- remaining `eqToHom`s have definitionally equal endpoints.
  erw [Category.id_comp, eqToHom_refl, Category.id_comp, Category.id_comp]
  rfl

instance (X Y : C × (D × E)) :
    IsIso ((enrichedTensorAssociatorInverse V C D E).map X Y) := by
  rw [enrichedTensorAssociatorInverse_map]
  infer_instance

/-- Inverse reassociation followed by forward reassociation is the identity enriched functor. -/
@[simp]
lemma enrichedTensorAssociatorInverse_comp :
    (enrichedTensorAssociatorInverse V C D E).comp V (enrichedTensorAssociator V C D E) =
      EnrichedFunctor.id V (C × (D × E)) :=
  EnrichedFunctor.lift_comp _ _ _ _

/-- Forward reassociation followed by inverse reassociation is the identity enriched functor: both
it and the identity lift the forward reassociation along itself. -/
@[simp]
lemma enrichedTensorAssociator_comp_inverse :
    (enrichedTensorAssociator V C D E).comp V (enrichedTensorAssociatorInverse V C D E) =
      EnrichedFunctor.id V ((C × D) × E) := by
  have h₁ := EnrichedFunctor.lift_unique (F := enrichedTensorAssociator V C D E)
    (obj := id) (hobj := fun _ ↦ rfl)
    ((enrichedTensorAssociator V C D E).comp V (enrichedTensorAssociatorInverse V C D E))
    (fun _ ↦ by simp) (by
      rw [EnrichedFunctor.comp_assoc, enrichedTensorAssociatorInverse_comp,
        EnrichedFunctor.comp_id])
  have h₂ := EnrichedFunctor.lift_unique (F := enrichedTensorAssociator V C D E)
    (obj := id) (hobj := fun _ ↦ rfl) (EnrichedFunctor.id V ((C × D) × E)) (fun _ ↦ rfl)
    (EnrichedFunctor.id_comp _)
  exact h₁.trans h₂.symm

end TauCeti
