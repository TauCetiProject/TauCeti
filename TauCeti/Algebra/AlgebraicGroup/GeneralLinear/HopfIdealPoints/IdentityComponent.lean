/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic

/-!
# Identity components of closed subgroups of `GLₙ` on matrices

Let `N` be the closed subgroup of `GLₙ` over a field `k` cut out by a Hopf ideal `I`, and let
`N°` be its identity component, cut out by `TauCeti.HopfIdeal.identityComponent`. Read as
subgroups of invertible matrices through `TauCeti.GeneralLinear.hopfIdealPointsSubgroup`, the
rational points of `N°` have finite index in those of `N`, over every field `k`.

The finite-type structure on the coordinate Hopf algebra of `GLₙ` needed by
`TauCeti.HopfIdeal.identityComponent` is the bundled `TauCeti.FiniteTypeCommHopfAlgCat.of`, whose
underlying Hopf algebra is the one carrying `TauCeti.GeneralLinear.hopfIdealPointsSubgroup`.

## Main results

* `TauCeti.GeneralLinear.isFiniteRelIndex_hopfIdealPointsSubgroup_identityComponent`: the matrix
  group `N°(k)` has finite index in `N(k)`.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- **The identity component of a closed subgroup of `GLₙ` has rational points of finite index.**
For the closed subgroup `N` of `GLₙ` cut out by `I`, the invertible matrices in `N°(k)` form a
subgroup of finite index in those of `N(k)`. -/
instance isFiniteRelIndex_hopfIdealPointsSubgroup_identityComponent
    (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    (hopfIdealPointsSubgroup n
        (I.identityComponent (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k n)))
        k).IsFiniteRelIndex
      (hopfIdealPointsSubgroup n I k) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    ← map_pointsMulEquiv_quotientPointsSubgroup, ← map_pointsMulEquiv_quotientPointsSubgroup,
    Subgroup.relIndex_map_map_of_injective _ _ (pointsMulEquiv n).injective]
  exact (HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent
    (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k n)) I).relIndex_ne_zero

end TauCeti.GeneralLinear
