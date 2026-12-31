/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Unipotent radicals and continuous homomorphisms on rational points

Let `G` be an affine group of finite type over a field `F` with a topology, and let `B` be a closed
subgroup with unipotent radical `N`. The rational points `N(F)` form a normal subgroup of `B(F)`.
This file bundles the quotient map `B(F) → B(F) ⧸ N(F)` as a continuous homomorphism for the point
topology. If `B` is a parabolic subgroup, `B(F) ⧸ N(F)` plays the role of the Levi factor in
parabolic induction and restriction, and no splitting is chosen. The map is an abbreviation for
`QuotientTopGroup.mk`, so the API of quotient groups applies to it.

For a quotient homomorphism `B → M` of algebraic groups, the continuous homomorphism `B(F) → M(F)`
maps the unipotent radical of the inverse image of a closed subgroup `Q` of `M` into the unipotent
radical of `Q`.

## Main definitions

* `TauCeti.HopfIdeal.leviQuotientMap`: the quotient homomorphism `B(F) → B(F) ⧸ N(F)`.

## Main results

* `TauCeti.HopfIdeal.quotientPointsMap_mem_unipotentRadicalPoints`: on rational points, the
  unipotent radical of the inverse image of `Q` maps into the unipotent radical of `Q`.
-/

public section

open CategoryTheory
open TauCeti.PointTopology (quotientPointsMap)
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

variable {B}

/-- Let `B → M` be a quotient homomorphism from a closed subgroup `B` of `G`, and let `B'` be the
inverse image in `B` of a closed subgroup `Q` of `M`. The map `B(F) → M(F)` takes the rational
points of `R_u(B')` into those of `R_u(Q)`. -/
theorem quotientPointsMap_mem_unipotentRadicalPoints {M : FiniteTypeCommHopfAlgCat.{u, u} F}
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj B} (hp : Function.Injective p.hom)
    {J : HopfIdeal F M} (g : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F))
    (hg : g.val ∈ HopfIdeal.unipotentRadicalPoints (G := G) ((J.map p.hom).comapOfSurjective
      (CommHopfAlgCat.mkQuotient G.obj B).hom (CommHopfAlgCat.mkQuotient_surjective _ _))) :
    quotientPointsMap F p g ∈ J.unipotentRadicalPoints := by
  have hJ : (J.map p.hom).comap p.hom = J := SetLike.ext fun x ↦ mem_comap.trans
    (mem_map_iff_of_faithfullyFlat p.hom (p.faithfullyFlat_of_injective hp))
  have hle := unipotentRadical_comap_le (Q := M) (G := FiniteTypeCommHopfAlgCat.quotient G B)
    (J.map p.hom) p
  rw [hJ] at hle
  refine (PointTopology.quotientPointsMap_mem_quotientPointsSubgroup_iff p).mpr
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj ?_ _ hg)
  rw [unipotentRadical_comapOfSurjective (Q := FiniteTypeCommHopfAlgCat.quotient G B)]
  exact comapOfSurjective_mono _ _ (map_le_iff.mpr fun _ hx ↦ mem_comap.mp (hle hx))

end TauCeti.HopfIdeal
