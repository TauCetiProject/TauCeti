/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.MonoidAlgebra.Adjoin

/-!
# The point topology on a diagonalizable group

Let `A` be a commutative `R`-algebra with a topology. The points of the diagonalizable group `D(G)`
with values in `A` are the homomorphisms `G →* Aˣ` (`TauCeti.DiagonalizableGroup.pointsMulEquiv`).
This file shows that the value of a point at an element of `G` depends continuously on the point,
for the point topology and the units topology, and that over a topological semiring these values
detect the continuity of maps into the points. If `G` is free abelian and `A` is a topological
semiring, the values on a basis of `G` describe the topology completely
(`TauCeti.SplitTorus.isHomeomorph_pointsMulEquiv_trans_charEquiv`).

## Main results

* `TauCeti.DiagonalizableGroup.continuous_pointsMulEquiv_apply`: the value of a point at a character
  depends continuously on the point.
* `TauCeti.DiagonalizableGroup.continuous_iff_continuous_pointsMulEquiv_apply`: a map into the
  points is continuous exactly when its value at every character is.
-/

public section

open WithConv TauCeti.PointTopology

namespace TauCeti.DiagonalizableGroup

variable {R A G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
  [Group G]

/-- The value of a point of a diagonalizable group `D(G)` at a character `g` of the group depends
continuously on the point, for the point topology and the units topology. -/
@[fun_prop]
theorem continuous_pointsMulEquiv_apply (g : G) :
    Continuous fun x : WithConv (MonoidAlgebra R G →ₐ[R] A) ↦ pointsMulEquiv x g :=
  (GroupLike.continuous_characterValue (A := A) (⟨.single g 1,
    MonoidAlgebra.isGroupLikeElem_single_one _⟩ : GroupLike R (MonoidAlgebra R G))).congr
      fun x ↦ Units.ext (by simp)

/-- A map into the points of a diagonalizable group `D(G)` is continuous exactly when its value at
every character `g` of the group is, for the point topology and the units topology. -/
theorem continuous_iff_continuous_pointsMulEquiv_apply [IsTopologicalSemiring A] {T : Type*}
    [TopologicalSpace T] {f : T → WithConv (MonoidAlgebra R G →ₐ[R] A)} :
    Continuous f ↔ ∀ g, Continuous fun t ↦ pointsMulEquiv (f t) g := by
  -- The monomials generate `R[G]`, so continuity can be tested on them.
  have h : Algebra.adjoin R (Set.range (MonoidAlgebra.of R G)) = ⊤ := by
    rw [← Set.image_univ, MonoidAlgebra.adjoin_image_of_eq_top Submonoid.closure_univ]
  exact ⟨fun hf g ↦ (continuous_pointsMulEquiv_apply g).comp hf, fun hf ↦
    ((isEmbedding_eval_generators h).comp isHomeomorph_ofConv.isEmbedding).continuous_iff.2 <|
      continuous_pi fun g ↦ (Units.continuous_val.comp (hf g)).congr fun t ↦ by simp⟩

end TauCeti.DiagonalizableGroup
