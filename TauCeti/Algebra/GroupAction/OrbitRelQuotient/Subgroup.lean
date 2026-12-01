/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The orbit space of a subgroup over the orbit space of the group

For a subgroup `K` of a group `G` acting on `X`, every `K`-orbit lies in a `G`-orbit, so the
inequality of orbit relations `MulAction.orbitRel_subgroup_le` gives a projection
`Setoid.map_of_le : X ⧸ K → X ⧸ G`. This file identifies it with the map of orbit spaces
`MulActionHom.orbitRelQuotientMap` induced by the identity of `X`, which is equivariant along the
inclusion `K → G`, so that general results about induced maps of orbit spaces apply to it.

Finiteness of orbit spaces passes to subgroups of finite relative index: each `K`-orbit is a finite
union of `(H ⊓ K)`-orbits, and each of those lies in an `H`-orbit.

## Main declarations

* `Setoid.map_of_le_orbitRel_subgroup_le`: the projection `X ⧸ K → X ⧸ G` is the map of orbit
  spaces induced by the identity of `X`.
* `MulAction.finite_orbitRel_quotient_of_relIndex_ne_zero`: if `H ⊓ K` has finite index in `K`
  and `K` has finitely many orbits, then so does `H`.
-/

public section

namespace Setoid

/-- For a subgroup `K` of `G`, the projection `X ⧸ K → X ⧸ G` given by the inequality of orbit
relations is the map of orbit spaces induced by the identity of `X`, equivariant along the
inclusion `K → G`. -/
@[to_additive /-- For an additive subgroup `K` of `G`, the projection `X ⧸ K → X ⧸ G` given by
the inequality of orbit relations is the map of orbit spaces induced by the identity of `X`,
equivariant along the inclusion `K → G`. -/]
theorem map_of_le_orbitRel_subgroup_le {G X : Type*} [Group G] [MulAction G X]
    (K : Subgroup G) :
    map_of_le (MulAction.orbitRel_subgroup_le (α := X) K) =
      MulActionHom.orbitRelQuotientMap
        (⟨id, fun _ _ ↦ rfl⟩ : X →ₑ[(Subtype.val : K → G)] X) := by
  refine Quotient.mk_surjective.injective_comp_right ?_
  dsimp only
  rw [map_of_le_comp_mk, MulActionHom.orbitRelQuotientMap_comp_mk]
  -- The coercion of the structure literal `⟨id, _⟩` to a function is `id` by definition.
  change _ = _ ∘ id
  exact (Function.comp_id _).symm

end Setoid

namespace MulAction

/-- If `H ⊓ K` has finite index in `K` and `K` has finitely many orbits on `X`, then `H` has
finitely many orbits on `X`. -/
@[to_additive /-- If `H ⊓ K` has finite index in `K` and `K` has finitely many orbits on `X`,
then `H` has finitely many orbits on `X`. -/]
theorem finite_orbitRel_quotient_of_relIndex_ne_zero {G X : Type*} [Group G] [MulAction G X]
    {H K : Subgroup G} [Finite (orbitRel.Quotient K X)] (h : H.relIndex K ≠ 0) :
    Finite (orbitRel.Quotient H X) := by
  have : Finite (orbitRel.Quotient (H.subgroupOf K) X) :=
    Subgroup.finite_quotient_of_finite_quotient_of_index_ne_zero h
  refine .of_surjective (α := orbitRel.Quotient (H.subgroupOf K) X)
    (Quotient.map' id fun x y hxy ↦ ?_) fun q ↦
    Quotient.inductionOn' q fun x ↦ ⟨Quotient.mk'' x, rfl⟩
  obtain ⟨k, hk⟩ := hxy
  exact ⟨⟨k, Subgroup.mem_subgroupOf.1 k.property⟩, hk⟩

end MulAction
