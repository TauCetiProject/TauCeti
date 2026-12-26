/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PreservesFinite

/-!
# Exact functors between stable quasicategories

A functor `F : C ⟶ D` between stable quasicategories preserves finite limits if and only if it
preserves finite colimits (Lurie, *Higher Algebra*, Proposition 1.1.4.1).

For a functor between pointed quasicategories, preservation of finite limits reduces
to preservation of zero vertices and pullback squares when the source has finite limits.
The dual criterion uses pushout squares. In stable quasicategories the two kinds of
squares coincide, giving `SSet.IsStable.preservesFiniteLimits_iff_preservesFiniteColimits`.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.4.1.
* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.7.
-/

public section

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

universe u

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- **Higher Algebra, Proposition 1.1.4.1 (`stable_exact_iff`):** a functor between stable
quasicategories preserves finite limits if and only if it preserves finite colimits. -/
theorem IsStable.preservesFiniteLimits_iff_preservesFiniteColimits [C.IsStable] [D.IsStable]
    (F : C ⟶ D) :
    PreservesFiniteLimits F ↔ PreservesFiniteColimits F := by
  rw [preservesFiniteLimits_iff_of_hasZeroVertex IsStable.hasZeroVertex IsStable.hasZeroVertex F
      (fun _ _ p ↦ IsStable.exists_isLimit p),
    preservesFiniteColimits_iff_of_hasZeroVertex IsStable.hasZeroVertex IsStable.hasZeroVertex F
      (fun _ _ p ↦ IsStable.exists_isColimit p)]
  simp only [IsStable.isPullbackSquare_iff_isPushoutSquare]

end SSet
