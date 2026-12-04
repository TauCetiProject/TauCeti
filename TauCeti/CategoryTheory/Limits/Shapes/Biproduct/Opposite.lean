/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Finite biproducts in the opposite category

The opposite of a preadditive category with finite biproducts has finite biproducts: a finite
product in `C` is a finite coproduct in `Cᵒᵖ`, and in a preadditive category a finite coproduct is
a biproduct. This is the finite analogue of Mathlib's instance for binary biproducts.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- The opposite of a preadditive category with finite biproducts has finite biproducts. -/
instance hasFiniteBiproducts_opposite [HasFiniteBiproducts C] : HasFiniteBiproducts Cᵒᵖ :=
  .of_hasFiniteCoproducts

end CategoryTheory.Limits
