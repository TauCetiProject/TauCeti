/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The componentwise braiding on a product of braided categories

Mathlib's `CategoryTheory.MonoidalCategory.prodMonoidal` makes the product `C₁ × C₂` of monoidal
categories monoidal componentwise. This file adds the componentwise braiding
`β_ X Y = (β_ X.1 Y.1).prod (β_ X.2 Y.2)` when `C₁` and `C₂` are braided, and observes that it is
a symmetry when `C₁` and `C₂` are symmetric.

## Main definitions

* `TauCeti.prodBraided`: the braided monoidal category `C₁ × C₂`.
* `TauCeti.prodSymmetric`: the symmetric monoidal category `C₁ × C₂`.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁]
variable (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory C₂]

/-- The componentwise braiding makes the product of braided categories braided. -/
@[simps! braiding]
instance prodBraided [BraidedCategory C₁] [BraidedCategory C₂] : BraidedCategory (C₁ × C₂) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f := Prod.hom_ext (braiding_naturality_right X.1 f.1)
    (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f Z := Prod.hom_ext (braiding_naturality_left f.1 Z.1)
    (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z := Prod.hom_ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := Prod.hom_ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_reverse X.2 Y.2 Z.2)

/-- The componentwise symmetry makes the product of symmetric categories symmetric. -/
instance prodSymmetric [SymmetricCategory C₁] [SymmetricCategory C₂] :
    SymmetricCategory (C₁ × C₂) where
  symmetry X Y := Prod.hom_ext (SymmetricCategory.symmetry X.1 Y.1)
    (SymmetricCategory.symmetry X.2 Y.2)

end TauCeti
