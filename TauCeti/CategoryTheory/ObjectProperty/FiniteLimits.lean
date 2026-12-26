/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Properties of objects closed under finite limits

A limit is a subobject of a product. So in a category with finite products a property of objects
that is closed under subobjects and finite products is closed under finite limits. In a preadditive
category finite products are finite coproducts, so closure under finite coproducts implies closure
under finite products.

## Main results

* `CategoryTheory.ObjectProperty.isClosedUnderFiniteProducts_of_isClosedUnderFiniteCoproducts`:
  finite products from finite coproducts in a preadditive category.
* `CategoryTheory.ObjectProperty.isClosedUnderFiniteLimits_of_isClosedUnderSubobjects`:
  finite limits from subobjects and finite products.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C]

/-- In a preadditive category a property closed under finite coproducts is closed under finite
products, because a finite product is also a coproduct. -/
instance isClosedUnderFiniteProducts_of_isClosedUnderFiniteCoproducts [Preadditive C]
    (P : ObjectProperty C) [P.IsClosedUnderFiniteCoproducts] : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape κ _ := ⟨by
    rintro N ⟨p⟩
    let e : p.diag ≅ Discrete.functor fun j => p.diag.obj ⟨j⟩ := Discrete.natIsoFunctor
    have := Fintype.ofFinite κ
    exact P.prop_of_isColimit_cofan (biconeIsBilimitOfLimitConeOfIsLimit
      ((IsLimit.postcomposeHomEquiv e _).symm p.isLimit)).isColimit fun j => p.prop_diag_obj ⟨j⟩⟩

/-- In a category with finite products a property closed under subobjects and finite products is
closed under finite limits, because a limit is a subobject of a product. -/
instance isClosedUnderFiniteLimits_of_isClosedUnderSubobjects [HasFiniteProducts C]
    (P : ObjectProperty C) [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderFiniteProducts] : P.IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape K _ _ := ⟨by
    rintro N ⟨p⟩
    have : Mono (Pi.lift p.π.app) := ⟨fun g h hgh => p.isLimit.hom_ext fun k => by
      simpa using congrArg (· ≫ Pi.π p.diag.obj k) hgh⟩
    exact P.prop_of_mono (Pi.lift p.π.app) (P.prop_product p.prop_diag_obj)⟩

end CategoryTheory.ObjectProperty
