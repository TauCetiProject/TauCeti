/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Pair
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Points of the Borel in a Borel pair

The Iwasawa decomposition uses the Borel as a subgroup of the ambient group.
The torus projection instead acts on points of the Borel's coordinate ring.
`BorelPair.borelSubgroupContinuousMulEquiv` identifies the two groups with their
pointwise topologies.
-/

public noncomputable section

open WithConv

namespace TauCeti

open TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace BorelPair

variable (P : BorelPair H) (A : Type*) [CommRing A] [Algebra k A]

/-- The Borel as a subgroup of the ambient group of points. -/
abbrev borelSubgroup : Subgroup (WithConv (H →ₐ[k] A)) :=
  quotientPointsSubgroup H.obj P.borel (CommAlgCat.of k A)

variable [TopologicalSpace A]

open scoped PointTopology

/-- The multiplicative homeomorphism from the ambient subgroup to the intrinsic Borel points. -/
abbrev borelSubgroupContinuousMulEquiv :
    P.borelSubgroup A ≃ₜ* WithConv (CommHopfAlgCat.quotient H.obj P.borel →ₐ[k] A) :=
  (PointTopology.quotientPointsSubgroupContinuousMulEquiv A H.obj P.borel).symm

end BorelPair

end TauCeti
