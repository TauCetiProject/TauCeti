/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.CategoryTheory.Triangulated.Karoubi.Coproducts

/-!
# Idempotents split in derived categories

The derived category of an abelian category with countable coproducts and K-injective resolutions
has countable coproducts, so its idempotents split. This covers the unbounded derived categories
of modules over a ring and of module sheaves on a scheme.

## Main results

* The instance `IsIdempotentComplete (DerivedCategory C)`.

## References

* [Stacks Project, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW).
-/

public section

open CategoryTheory Limits

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  [TauCeti.HasKInjectiveResolutions C] [HasColimitsOfShape (Discrete ℕ) C]

/-- **Idempotents split in the derived category** of an abelian category with countable coproducts
and K-injective resolutions. -/
instance : IsIdempotentComplete (DerivedCategory C) :=
  Pretriangulated.isIdempotentComplete_of_hasCoproductsOfShape_nat _

end DerivedCategory
