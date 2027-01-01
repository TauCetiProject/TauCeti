/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite products and decompositions of the identity

In a preadditive category, a finite product `X` of objects `Z j` is a biproduct, so its identity is
the sum of the composites `X ⟶ Z j ⟶ X`. Hence a property of objects is closed under finite products
if it holds for every object whose identity is a finite sum of morphisms factoring through objects
with the property (`CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_sum_comp_eq_id`).
No biproducts are assumed to exist, and the property need not be closed under isomorphisms a priori.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

/-- **Closure under finite products from decompositions of the identity.** Suppose that `P` holds
for `X` whenever the identity of `X` is a finite sum `∑ j, p j ≫ i j` of morphisms factoring through
objects `Z j` for which `P` holds. Then `P` is closed under finite products. -/
theorem isClosedUnderFiniteProducts_of_sum_comp_eq_id {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C)
    (h : ∀ (J : Type) [Fintype J] (X : C) (Z : J → C) (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X),
      ∑ j, p j ≫ i j = 𝟙 X → (∀ j, P (Z j)) → P X) : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨d⟩
    have := Fintype.ofFinite J
    -- a finite limit cone in a preadditive category is a biproduct bicone
    let hc := (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor _).symm d.isLimit
    exact h J X _ _ _ (IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit hc))
      fun j ↦ d.prop_diag_obj ⟨j⟩⟩

end CategoryTheory.ObjectProperty
