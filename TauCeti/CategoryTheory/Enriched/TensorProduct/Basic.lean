/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.Tactic.ApplyFun
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Products and tensor products of enriched categories

If `C` is enriched in `V` and `D` is enriched in `W`, then `C × D` is enriched in the product
monoidal category `V × W`: Hom objects, identities and composition are taken componentwise.

When `C` and `D` are both enriched in a braided monoidal category `V`, the tensor product functor
`MonoidalCategory.tensor V : V × V ⥤ V` is monoidal, and transporting the `V × V`-enrichment of
`C × D` along it gives the tensor product of the two `V`-categories. Its Hom object from `(X, Y)`
to `(X', Y')` is `(X ⟶[V] X') ⊗ (Y ⟶[V] Y')`, its identities are tensor products of identities,
and its composition first applies the middle-four interchange `MonoidalCategory.tensorμ`, which
uses the braiding, and then composes in each factor. For categories enriched in cochain complexes
the braiding carries the Koszul sign, and this is the tensor product of differential graded
categories.

## Main definitions

* `TauCeti.prodEnrichedCategory`: the `V × W`-enrichment of `C × D`.
* `TauCeti.tensorEnrichedCategory`: the `V`-enrichment of `C × D` when `V` is braided.
* `TauCeti.tensorEnrichedCategoryUnderlying`: the ordinary comparison from the product of the
  underlying categories to the underlying tensor enrichment.

## Main results

* `TauCeti.eHom_tensor_eq`, `TauCeti.eId_tensor_eq` and `TauCeti.eComp_tensor_eq`: Hom objects,
  identities and composition of the tensor product, in terms of those of the two factors.
* `TauCeti.tensorHom_tensorHom_comp_eComp`: composition of tensor products of maps into the Hom
  objects of the two factors.
* `TauCeti.tensorEnrichedCategoryUnderlying_obj` and
  `TauCeti.tensorEnrichedCategoryUnderlying_map`: the object pairing and the unit point of the
  ordinary comparison.

## References

* G. M. Kelly, *Basic concepts of enriched category theory*, Section 1.4.
* `Mathlib.CategoryTheory.Enriched.Basic`, for `CategoryTheory.TransportEnrichment`, and
  `Mathlib.CategoryTheory.Monoidal.Braided.Basic`, for the monoidal structure on the tensor
  product functor.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Sections 1.3–1.4,
  printed pages 10–13, especially (1.22), for the canonical underlying comparison.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v₁ v₂ u₁ u₂ u₃ u₄

section Prod

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
  (W : Type u₂) [Category.{v₂} W] [MonoidalCategory W]
  (C : Type u₃) [EnrichedCategory V C] (D : Type u₄) [EnrichedCategory W D]

/-- The product of a `V`-category and a `W`-category is a category enriched in the product
monoidal category `V × W`, with Hom objects, identities and composition taken componentwise. -/
instance prodEnrichedCategory : EnrichedCategory (V × W) (C × D) where
  Hom X Y := (X.1 ⟶[V] Y.1, X.2 ⟶[W] Y.2)
  id X := (eId V X.1, eId W X.2)
  comp X Y Z := (eComp V X.1 Y.1 Z.1, eComp W X.2 Y.2 Z.2)
  id_comp X Y := Prod.hom_ext (e_id_comp V X.1 Y.1) (e_id_comp W X.2 Y.2)
  comp_id X Y := Prod.hom_ext (e_comp_id V X.1 Y.1) (e_comp_id W X.2 Y.2)
  assoc X Y Z T := Prod.hom_ext (e_assoc V X.1 Y.1 Z.1 T.1) (e_assoc W X.2 Y.2 Z.2 T.2)

variable {V W C D}

/-- The Hom object of a product of enriched categories is the pair of Hom objects. -/
lemma eHom_prod_eq (X Y : C × D) :
    (X ⟶[V × W] Y) = (X.1 ⟶[V] Y.1, X.2 ⟶[W] Y.2) :=
  rfl

/-- The identity of an object of a product of enriched categories is the pair of identities. -/
lemma eId_prod_eq (X : C × D) :
    eId (V × W) X = (eId V X.1, eId W X.2) :=
  rfl

/-- Composition in a product of enriched categories is the pair of compositions. -/
lemma eComp_prod_eq (X Y Z : C × D) :
    eComp (V × W) X Y Z = (eComp V X.1 Y.1 Z.1, eComp W X.2 Y.2 Z.2) :=
  rfl

end Prod

section Tensor

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V]
  (C : Type u₃) [EnrichedCategory V C] (D : Type u₄) [EnrichedCategory V D]

/-- The **tensor product** of two categories enriched in a braided monoidal category `V`. The Hom
object from `(X, Y)` to `(X', Y')` is `(X ⟶[V] X') ⊗ (Y ⟶[V] Y')`; identities and composition are
described by `TauCeti.eId_tensor_eq` and `TauCeti.eComp_tensor_eq`. It is the `V × V`-enrichment
`TauCeti.prodEnrichedCategory` transported along the monoidal functor
`MonoidalCategory.tensor V`. -/
instance tensorEnrichedCategory : EnrichedCategory V (C × D) :=
  inferInstanceAs (EnrichedCategory V (TransportEnrichment (tensor V) (C × D)))

variable {V C D}

/-- The Hom object of the tensor product of two enriched categories is the tensor product of the
Hom objects of the two factors. -/
lemma eHom_tensor_eq (X Y : C × D) :
    (X ⟶[V] Y) = (X.1 ⟶[V] Y.1) ⊗ (X.2 ⟶[V] Y.2) :=
  rfl

/-- The identity of an object of the tensor product of two enriched categories is the tensor
product of the identities of its two components. -/
@[reassoc]
lemma eId_tensor_eq (X : C × D) :
    eId V X = (λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2) :=
  rfl

/-- Composition in the tensor product of two enriched categories: interchange the two middle
factors with `MonoidalCategory.tensorμ`, then compose in each factor. -/
@[reassoc]
lemma eComp_tensor_eq (X Y Z : C × D) :
    eComp V X Y Z =
      tensorμ (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2) (Y.1 ⟶[V] Z.1) (Y.2 ⟶[V] Z.2) ≫
        (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2) :=
  rfl

/-- Composition in the tensor product of two enriched categories, applied to tensor products of
maps into the Hom objects of the two factors: interchange the domains with
`MonoidalCategory.tensorμ`, then compose in each factor. -/
@[reassoc]
lemma tensorHom_tensorHom_comp_eComp {P₁ Q₁ P₂ Q₂ : V} {x x' x'' : C} {y y' y'' : D}
    (f₁ : P₁ ⟶ (x ⟶[V] x')) (g₁ : Q₁ ⟶ (y ⟶[V] y')) (f₂ : P₂ ⟶ (x' ⟶[V] x''))
    (g₂ : Q₂ ⟶ (y' ⟶[V] y'')) :
    ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ eComp V ((x, y) : C × D) (x', y') (x'', y'') =
      tensorμ P₁ Q₁ P₂ Q₂ ≫
        (((f₁ ⊗ₘ f₂) ≫ eComp V x x' x'') ⊗ₘ ((g₁ ⊗ₘ g₂) ≫ eComp V y y' y'')) := by
  rw [eComp_tensor_eq, tensorμ_natural_assoc, tensorHom_comp_tensorHom]

end Tensor

section Underlying

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₃} [EnrichedCategory V C] {D : Type u₄} [EnrichedCategory V D]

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
  have key := Functor.LaxMonoidal.left_unitality_inv (tensor V) (𝟙_ (V × V))
  simp only [tensor_obj, tensor_ε, tensor_μ, tensor_map, prodMonoidal_tensorUnit,
    prodMonoidal_leftUnitor, Iso.prod_inv] at key
  rw [tensorμ_natural_assoc, leftUnitor_inv_comp_tensorHom_assoc, reassoc_of% key]

variable (C D)

/-- Compare the product of the underlying categories with the underlying tensor enrichment.
An ordinary pair of arrows is mapped by tensoring their unit points. -/
@[implicit_reducible, simps obj]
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
    · exact Function.LeftInverse.injective (g := ForgetEnrichment.homOf V)
        (ForgetEnrichment.homOf_homTo V)
  map_comp {X Y Z} f g := by
    apply_fun ForgetEnrichment.homTo V
    · simpa using (tensorPoint_comp V
        (X := (ForgetEnrichment.to V X.1, ForgetEnrichment.to V X.2))
        (Y := (ForgetEnrichment.to V Y.1, ForgetEnrichment.to V Y.2))
        (Z := (ForgetEnrichment.to V Z.1, ForgetEnrichment.to V Z.2))
        (ForgetEnrichment.homTo V f.1)
        (ForgetEnrichment.homTo V f.2) (ForgetEnrichment.homTo V g.1)
        (ForgetEnrichment.homTo V g.2)).symm
    · exact Function.LeftInverse.injective (g := ForgetEnrichment.homOf V)
        (ForgetEnrichment.homOf_homTo V)

variable {C D}

/-- The unit point of the comparison on a pair of ordinary arrows. -/
@[simp]
lemma tensorEnrichedCategoryUnderlying_map
    {X Y : ForgetEnrichment V C × ForgetEnrichment V D} (f : X ⟶ Y) :
    ForgetEnrichment.homTo V ((tensorEnrichedCategoryUnderlying V C D).map f) =
      (λ_ (𝟙_ V)).inv ≫
        (ForgetEnrichment.homTo V f.1 ⊗ₘ ForgetEnrichment.homTo V f.2) := by
  simp only [tensorEnrichedCategoryUnderlying, ForgetEnrichment.homTo_homOf]

end Underlying

end TauCeti
