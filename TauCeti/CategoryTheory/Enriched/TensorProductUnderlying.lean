/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct
public import Mathlib.Tactic.ApplyFun

/-!
# Underlying comparison for the tensor product of enriched categories

The product of the underlying categories maps to the underlying category of the tensor
product enrichment. A pair of unit points is tensored after the inverse left unitor.
This comparison requires no cartesianness or faithfulness of the unit-point functor.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Sections 1.3–1.4,
  printed pages 10–13: underlying categories and the tensor product of enriched categories.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u u₁ u₂ u₃

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]

@[reassoc]
private lemma tensorUnit_interchange :
    (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) ≫
        tensorμ (𝟙_ V) (𝟙_ V) (𝟙_ V) (𝟙_ V) =
      (λ_ (𝟙_ V)).inv ≫ ((λ_ (𝟙_ V)).inv ⊗ₘ (λ_ (𝟙_ V)).inv) := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

variable {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

private lemma tensorPoint_comp {X Y Z : C × D}
    (f : 𝟙_ V ⟶ X.1 ⟶[V] Y.1) (g : 𝟙_ V ⟶ X.2 ⟶[V] Y.2)
    (h : 𝟙_ V ⟶ Y.1 ⟶[V] Z.1) (k : 𝟙_ V ⟶ Y.2 ⟶[V] Z.2) :
    (λ_ (𝟙_ V)).inv ≫
        (((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g)) ⊗ₘ
          ((λ_ (𝟙_ V)).inv ≫ (h ⊗ₘ k))) ≫ eComp V X Y Z =
      (λ_ (𝟙_ V)).inv ≫
        (((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ h) ≫ eComp V X.1 Y.1 Z.1) ⊗ₘ
          ((λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ k) ≫ eComp V X.2 Y.2 Z.2)) := by
  rw [eComp_tensor_eq]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [tensorμ_natural_assoc, tensorUnit_interchange_assoc]

variable (C D)

/-- Compare the product of the underlying categories with the underlying tensor enrichment.
An ordinary pair of arrows is mapped by tensoring their unit points. -/
@[implicit_reducible]
def tensorEnrichedCategoryUnderlying :
    ForgetEnrichment V C × ForgetEnrichment V D ⥤ ForgetEnrichment V (C × D) where
  obj X := ForgetEnrichment.of V (ForgetEnrichment.to V X.1, ForgetEnrichment.to V X.2)
  map f := ForgetEnrichment.homOf V
    ((λ_ (𝟙_ V)).inv ≫
      (ForgetEnrichment.homTo V f.1 ⊗ₘ ForgetEnrichment.homTo V f.2))
  map_id X := by
    apply_fun ForgetEnrichment.homTo V
    · simpa using (eId_tensor_eq (ForgetEnrichment.to V X.1,
        ForgetEnrichment.to V X.2)).symm
    · intro f g h
      simpa using congrArg (ForgetEnrichment.homOf V) h
  map_comp {X Y Z} f g := by
    apply_fun ForgetEnrichment.homTo V
    · simpa using (tensorPoint_comp V
        (X := (ForgetEnrichment.to V X.1, ForgetEnrichment.to V X.2))
        (Y := (ForgetEnrichment.to V Y.1, ForgetEnrichment.to V Y.2))
        (Z := (ForgetEnrichment.to V Z.1, ForgetEnrichment.to V Z.2))
        (ForgetEnrichment.homTo V f.1)
        (ForgetEnrichment.homTo V f.2) (ForgetEnrichment.homTo V g.1)
        (ForgetEnrichment.homTo V g.2)).symm
    · intro f g h
      simpa using congrArg (ForgetEnrichment.homOf V) h

variable {C D}

/-- The unit point of the comparison on a pair of ordinary arrows. -/
@[simp]
lemma tensorEnrichedCategoryUnderlying_map
    {X Y : ForgetEnrichment V C × ForgetEnrichment V D} (f : X ⟶ Y) :
    ForgetEnrichment.homTo V ((tensorEnrichedCategoryUnderlying V C D).map f) =
      (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V f.1 ⊗ₘ ForgetEnrichment.homTo V f.2) :=
  rfl

/-- After an enriched functor, its map on the whole tensor Hom object acts on the paired point. -/
@[simp]
lemma tensorEnrichedCategoryUnderlying_comp_map {E : Type u₃} [EnrichedCategory V E]
    (H : EnrichedFunctor V (C × D) E)
    {X Y : ForgetEnrichment V C × ForgetEnrichment V D} (f : X ⟶ Y) :
    ForgetEnrichment.homTo V (((tensorEnrichedCategoryUnderlying V C D) ⋙ H.forget).map f) =
      ((λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V f.1 ⊗ₘ ForgetEnrichment.homTo V f.2)) ≫ H.map _ _ :=
  rfl

end TauCeti
