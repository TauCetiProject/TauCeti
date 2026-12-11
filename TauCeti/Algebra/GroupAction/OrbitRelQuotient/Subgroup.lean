/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# The orbit space of a subgroup over the orbit space of the group

For a subgroup `K` of a group `G` acting on `X`, every `K`-orbit lies in a `G`-orbit, so the
inequality of orbit relations `MulAction.orbitRel_subgroup_le` gives a projection
`Setoid.map_of_le : X ⧸ K → X ⧸ G`. This file identifies it with the map of orbit spaces
`MulActionHom.orbitRelQuotientMap` induced by the identity of `X`, which is equivariant along the
inclusion `K → G`, so that general results about induced maps of orbit spaces apply to it.

## Main declarations

* `Setoid.map_of_le_orbitRel_subgroup_le`: the projection `X ⧸ K → X ⧸ G` is the map of orbit
  spaces induced by the identity of `X`.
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
