/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CharacterValue

/-!
# The point topology on a diagonalizable group

Let `A` be a commutative `R`-algebra with a topology. The points of the diagonalizable group `D(G)`
with values in `A` are the homomorphisms `G →* Aˣ` (`TauCeti.DiagonalizableGroup.pointsMulEquiv`).
This file shows that the value of a point at an element of `G` depends continuously on the point,
for the point topology and the units topology. If `G` is free abelian and `A` is a topological
semiring, the values on a basis of `G` describe the topology completely
(`TauCeti.SplitTorus.isHomeomorph_pointsMulEquiv_trans_charEquiv`).

## Main results

* `TauCeti.DiagonalizableGroup.continuous_pointsMulEquiv_apply`: the value of a point at a character
  depends continuously on the point.
-/

public section

open WithConv TauCeti.PointTopology

namespace TauCeti.DiagonalizableGroup

variable {R A G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
  [CommGroup G]

/-- The value of a point of a diagonalizable group `D(G)` at a character `g` of the group depends
continuously on the point, for the point topology and the units topology. -/
@[fun_prop]
theorem continuous_pointsMulEquiv_apply (g : G) :
    Continuous fun x : WithConv (MonoidAlgebra R G →ₐ[R] A) ↦ pointsMulEquiv x g :=
  (GroupLike.continuous_characterValue (A := A) (⟨.single g 1,
    MonoidAlgebra.isGroupLikeElem_single_one _⟩ : GroupLike R (MonoidAlgebra R G))).congr
      fun x ↦ Units.ext (by simp)

end TauCeti.DiagonalizableGroup
