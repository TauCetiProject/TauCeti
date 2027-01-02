/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Monad.Limits
import TauCeti.Algebra.Homology.HomotopyCategory.Product

/-!
# Products in the derived category via K-injective resolutions

For an abelian category with a derived category and K-injective resolutions,
`DerivedCategory.hasLimitsOfShape_discrete_of_hasKInjectiveResolutions` gives products
in the derived category for each index type for which the abelian category has products.
It requires no exactness of these products.

## References

* The Stacks Project, *Injectives*, Lemma 19.13.4, Tag 07D9, for Grothendieck abelian categories.
* `TauCeti.kInjectiveReplacementAdjunction` and `CategoryTheory.hasLimitsOfShape_of_reflective`.
* The reflection argument for coproducts in
  `TauCeti.Algebra.Homology.DerivedCategory.Coproduct`.
-/

public section

open CategoryTheory Limits

universe w' w v u

namespace DerivedCategory

/-- If an abelian category with a derived category has K-injective resolutions and products
indexed by `J`, its derived category has products indexed by `J`. -/
-- Give the existing instance for exact products priority when both apply.
instance (priority := low) hasLimitsOfShape_discrete_of_hasKInjectiveResolutions
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    [TauCeti.HasKInjectiveResolutions C] {J : Type w'} [HasLimitsOfShape (Discrete J) C] :
    HasLimitsOfShape (Discrete J) (DerivedCategory C) := by
  have : Reflective (TauCeti.kInjectiveReplacement C) :=
    { L := Qh, adj := TauCeti.kInjectiveReplacementAdjunction C }
  exact hasLimitsOfShape_of_reflective (TauCeti.kInjectiveReplacement C)

end DerivedCategory
