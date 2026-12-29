/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Rational points modulo the unipotent radical, as topological groups

Let `G` be an affine group of finite type over a field `F` with a topology, and let `B` be a closed
subgroup with unipotent radical `N`. The rational points `N(F)` form a normal subgroup of `B(F)`.
This file bundles the quotient map `B(F) → B(F) ⧸ N(F)` as a continuous homomorphism for the point
topology. If `B` is a parabolic subgroup, `B(F) ⧸ N(F)` plays the role of the Levi factor in
parabolic induction and restriction, and no splitting is chosen.

## Main definitions

* `TauCeti.HopfIdeal.leviQuotientMap`: the quotient homomorphism `B(F) → B(F) ⧸ N(F)`.

## Main results

* `TauCeti.HopfIdeal.ker_leviQuotientMap`: its kernel is `N(F)`.
* `TauCeti.HopfIdeal.leviQuotientMap_surjective`: it is surjective.
-/

public section

open scoped TauCeti.PointTopology

namespace TauCeti.HopfIdeal

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  (B : HopfIdeal F G)

/-- The quotient homomorphism `B(F) → B(F) ⧸ N(F)`, for the closed subgroup `B` cut out by a Hopf
ideal and its unipotent radical `N`. For a parabolic subgroup, `B(F) ⧸ N(F)` plays the role of the
Levi factor, and no splitting is chosen. -/
noncomputable abbrev leviQuotientMap :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F) →ₜ*
      CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F) ⧸
        B.unipotentRadicalPoints.subgroupOf _ :=
  QuotientTopGroup.mk _

/-- The kernel of `B(F) → B(F) ⧸ N(F)` is `N(F)`. -/
theorem ker_leviQuotientMap :
    B.leviQuotientMap.toMonoidHom.ker = B.unipotentRadicalPoints.subgroupOf _ :=
  QuotientGroup.ker_mk' _

/-- The homomorphism `B(F) → B(F) ⧸ N(F)` is surjective. -/
theorem leviQuotientMap_surjective : Function.Surjective B.leviQuotientMap :=
  QuotientGroup.mk'_surjective _

end TauCeti.HopfIdeal
