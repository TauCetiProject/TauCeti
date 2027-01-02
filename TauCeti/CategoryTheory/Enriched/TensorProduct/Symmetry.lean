/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu

/-!
# Symmetry of tensor products of enriched categories

For categories enriched in a symmetric monoidal category, swapping the two object coordinates and
applying the base symmetry to each whole Hom object defines an enriched functor between the two
orders of the tensor product. The identity law follows from compatibility of the symmetry with the
unitors. The composition law is the four-variable middle-four compatibility.

Swapping twice is the identity enriched functor. Since `tensorEnrichedSwap_comp` holds for arbitrary
`C` and `D`, it also covers the reverse order.

## Main results

* `TauCeti.tensorEnrichedSwap`: the enriched swap from `C × D` to `D × C`.
* `TauCeti.tensorEnrichedSwap_map`: its map on each whole enriched Hom object.
* `TauCeti.tensorEnrichedSwap_comp`: involutivity of the swap.

## References

* S. Eilenberg and G. M. Kelly, *Closed Categories*, Chapter III, §3, Proposition 3.4.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, §1.4.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u₁ u₂

namespace TauCeti

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C]
  {D : Type u₂} [EnrichedCategory V D]

/-- Tensoring two enriched identity points and then swapping gives the points in swapped order. -/
theorem tensorUnit_braiding (A B : V) (u : 𝟙_ V ⟶ A) (v : 𝟙_ V ⟶ B) :
    (λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ v) ≫ (β_ A B).hom =
      (λ_ (𝟙_ V)).inv ≫ (v ⊗ₘ u) := by
  rw [BraidedCategory.braiding_naturality, leftUnitor_inv_braiding_assoc, ← unitors_inv_equal]

/-- Swap two factors of the tensor product of enriched categories. On every whole Hom object this
is the forward symmetry in the enriching category. -/
def tensorEnrichedSwap : EnrichedFunctor V (C × D) (D × C) where
  obj := Prod.swap
  map X Y := (β_ (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)).hom
  map_id X := by
    rw [eId_tensor_eq, eId_tensor_eq]
    simpa [Prod.swap, Category.assoc] using
      tensorUnit_braiding (V := V) (X.1 ⟶[V] X.1) (X.2 ⟶[V] X.2)
        (eId V X.1) (eId V X.2)
  map_comp X Y Z := by
    rw [eComp_tensor_eq, eComp_tensor_eq]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality]
    rw [← Category.assoc, tensorμ_comp_braiding (C := V)]
    simp [Prod.swap]

@[simp]
theorem tensorEnrichedSwap_obj (X : C × D) :
    (tensorEnrichedSwap (V := V) (C := C) (D := D)).obj X = X.swap := rfl

/-- The enriched swap is the forward base symmetry on the entire tensor-product Hom object. -/
@[simp]
theorem tensorEnrichedSwap_map (X Y : C × D) :
    (tensorEnrichedSwap (V := V) (C := C) (D := D)).map X Y =
      (β_ (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)).hom := rfl

/-- Swapping the tensor factors and then swapping them back is the identity enriched functor. -/
@[simp]
theorem tensorEnrichedSwap_comp :
    (tensorEnrichedSwap (V := V) (C := C) (D := D)).comp V
      (tensorEnrichedSwap (V := V) (C := D) (D := C)) = EnrichedFunctor.id V (C × D) := by
  apply EnrichedFunctor.ext V (fun X ↦ Prod.swap_swap X)
  intro X Y
  change ((β_ (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)).hom ≫
    (β_ (X.2 ⟶[V] Y.2) (X.1 ⟶[V] Y.1)).hom) ≫ eqToHom _ = 𝟙 _
  rw [SymmetricCategory.symmetry]
  simp

end TauCeti
