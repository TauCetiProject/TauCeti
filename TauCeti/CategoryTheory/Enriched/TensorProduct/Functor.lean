/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.EnrichedCat
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Tensor products of enriched functors

Two functors enriched in a braided monoidal category induce an enriched functor between the
tensor products of their source and target categories. It pairs their object maps and tensors
their maps on entire Hom objects. This assignment preserves identities and composition exactly,
and hence defines an ordinary functor on pairs of bundled enriched categories.

## Main definitions

* `CategoryTheory.EnrichedFunctor.tensor`: the tensor product `F.tensor G` of two enriched
  functors, allowing independent source and target object universes.
* `CategoryTheory.EnrichedCat.tensorFunctor`: the ordinary tensor bifunctor on `EnrichedCat`.

## References

* S. Eilenberg and G. M. Kelly, *Closed Categories*, Chapter III, Section 3,
  Propositions 3.2 and 3.3.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 1.4.

The ordinary functor construction requires only a braiding; symmetry is unnecessary.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory

universe w v u₁ u₂ u₃ u₄ u₅ u₆ u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
  {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
  {C₃ : Type u₅} {D₃ : Type u₆}
  [EnrichedCategory V C₁] [EnrichedCategory V D₁]
  [EnrichedCategory V C₂] [EnrichedCategory V D₂]
  [EnrichedCategory V C₃] [EnrichedCategory V D₃]

namespace EnrichedFunctor

open TauCeti

/-- The tensor product of two enriched functors acts componentwise on objects and tensors their
maps on Hom objects. -/
def tensor (F : EnrichedFunctor V C₁ C₂) (G : EnrichedFunctor V D₁ D₂) :
    EnrichedFunctor V (C₁ × D₁) (C₂ × D₂) where
  obj X := (F.obj X.1, G.obj X.2)
  map X Y := F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2
  map_id X := by
    rw [eId_tensor_eq, eId_tensor_eq]
    simp only [Category.assoc, tensorHom_comp_tensorHom, F.map_id, G.map_id]
  map_comp X Y Z := by
    rw [eComp_tensor_eq, eComp_tensor_eq]
    simp only [Category.assoc, tensorHom_comp_tensorHom, F.map_comp, G.map_comp]
    rw [tensorμ_natural_assoc (F.map X.1 Y.1) (G.map X.2 Y.2)
      (F.map Y.1 Z.1) (G.map Y.2 Z.2), tensorHom_comp_tensorHom]

/-- The object map of the tensor product pairs the original object maps. -/
@[simp]
lemma tensor_obj (F : EnrichedFunctor V C₁ C₂) (G : EnrichedFunctor V D₁ D₂) (X : C₁ × D₁) :
    (F.tensor G).obj X = (F.obj X.1, G.obj X.2) :=
  rfl

/-- The map on a tensor Hom object is the tensor of the original Hom-object arrows. -/
@[simp]
lemma tensor_map (F : EnrichedFunctor V C₁ C₂) (G : EnrichedFunctor V D₁ D₂) (X Y : C₁ × D₁) :
    (F.tensor G).map X Y = F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2 :=
  rfl

/-- Tensoring two identity enriched functors gives the identity enriched functor. -/
@[simp]
lemma tensor_id :
    (EnrichedFunctor.id V C₁).tensor (EnrichedFunctor.id V D₁) = EnrichedFunctor.id V (C₁ × D₁) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦
    -- Both object maps send `X` to `(X.1, X.2)`, so the transport `eqToHom` is the identity, and
    -- the tensor Hom object is `(X.1 ⟶[V] Y.1) ⊗ (X.2 ⟶[V] Y.2)` by `eHom_tensor_eq`.
    (Category.comp_id _).trans (id_tensorHom_id (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2))

/-- Tensoring composites of enriched functors agrees exactly with composing their tensors. -/
lemma tensor_comp (F : EnrichedFunctor V C₁ C₂) (G : EnrichedFunctor V D₁ D₂)
    (H : EnrichedFunctor V C₂ C₃) (K : EnrichedFunctor V D₂ D₃) :
    (F.comp V H).tensor (G.comp V K) = (F.tensor G).comp V (H.tensor K) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ by
    simp [tensor_map, EnrichedFunctor.comp, tensorHom_comp_tensorHom]

end EnrichedFunctor

namespace EnrichedCat

variable (V) in
/-- Tensor product as an ordinary bifunctor on bundled enriched categories. -/
def tensorFunctor :
    EnrichedCat.{w, v, u} V × EnrichedCat.{w, v, u} V ⥤ EnrichedCat.{w, v, u} V where
  obj C := EnrichedCat.of V (C.1 × C.2)
  map F := F.1.tensor F.2
  map_id _C := EnrichedFunctor.tensor_id
  map_comp F G := EnrichedFunctor.tensor_comp F.1 F.2 G.1 G.2

/-- The bundled tensor bifunctor has the product of the two object types as its object type. -/
@[simp]
lemma tensorFunctor_obj (C : EnrichedCat.{w, v, u} V × EnrichedCat.{w, v, u} V) :
    (tensorFunctor V).obj C = EnrichedCat.of V (C.1 × C.2) :=
  rfl

/-- The bundled tensor bifunctor maps a pair of enriched functors to their tensor product. -/
@[simp]
lemma tensorFunctor_map {C D : EnrichedCat.{w, v, u} V × EnrichedCat.{w, v, u} V} (F : C ⟶ D) :
    (tensorFunctor V).map F = F.1.tensor F.2 :=
  rfl

end EnrichedCat

end CategoryTheory
