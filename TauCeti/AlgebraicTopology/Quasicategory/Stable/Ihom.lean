/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero

/-!
# Stability of functor quasicategories

For a stable quasicategory `C` and any simplicial set `K`, the functor quasicategory
`Fun(K, C)` is stable (`SSet.isStable_ihom`). Taking `K = C` gives stability of the
quasicategory of endofunctors.

## References

* J. Lurie, *Higher Algebra*, Propositions 1.1.3.1 and 1.1.3.4.
* Compare `isStableCategory_ihom` in formal-math-library/quantum-topology,
  `library/Canon/Lemmas/InfinityCat/Stable/FunctorStable.lean` (4934c65b).
  Copyright 2026 Anthropic PBC, Apache 2.0.
* See also `SSet.isStable_piObj` for the product case.
-/

public section

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

universe u

/-- If `C` is a stable quasicategory and `K` is a simplicial set, then the functor
quasicategory `Fun(K, C)` is stable. -/
instance isStable_ihom {C K : SSet.{u}} [C.Quasicategory] [C.IsStable] :
    ((ihom K).obj C).IsStable where
  hasZeroVertex := IsStable.hasZeroVertex.ihom K
  exists_isLimit p :=
    slice.exists_isLimit_of_forall_evalAt fun s ↦ IsStable.exists_isLimit (p ≫ evalAt s C)
  exists_isColimit p :=
    coslice.exists_isColimit_of_forall_evalAt fun s ↦ IsStable.exists_isColimit (p ≫ evalAt s C)
  isPullbackSquare_iff_isPushoutSquare σ := by
    rw [isPullbackSquare_iff, slice.isLimit_iff_forall_evalAt fun s ↦
      IsStable.exists_isLimit (square.cospan σ ≫ evalAt s C),
      isPushoutSquare_iff, coslice.isColimit_iff_forall_evalAt fun s ↦
      IsStable.exists_isColimit (square.span σ ≫ evalAt s C)]
    exact forall_congr' fun s ↦ by
      rw [← isPullbackSquare_comp_iff_isLimit, ← isPushoutSquare_comp_iff_isColimit,
        IsStable.isPullbackSquare_iff_isPushoutSquare]

end SSet
