/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Index after adjoining a subgroup that meets a kernel trivially

Let `f : G →* M` be a homomorphism and `Ξ` a normal subgroup of `G` meeting `ker f` trivially, so
that `f` is injective on `Ξ`. For a subgroup `V ≤ ker f`, the index of `V ⊔ Ξ` splits into the
index of `V` in the kernel and the index of the image `f(Ξ)` in the image of `f`:

`[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`.

The typical instance is a degree map on an idele class group: `V` is a group of units, which has
degree zero, and `Ξ` is a lattice on which the degree is injective. The formula then says that the
quotient by `V ⊔ Ξ` is finite as soon as `V` has finite index in the degree-zero part and the
degrees of `Ξ` have finite index among all degrees.

The first factor comes from a general fact: adjoining a normal subgroup `N` that meets `K`
trivially does not change the index of a subgroup `V ≤ K` in `K`. The second is the identification
of `ker f ⊔ Ξ` with the preimage of `f(Ξ)`.

## Main results

* `Subgroup.relIndex_sup_sup_of_disjoint`: `[K ⊔ N : V ⊔ N] = [K : V]` for `V ≤ K`, `N` normal
  and `K ⊓ N = 1`.
* `Subgroup.index_sup_ker`: `[G : Ξ ⊔ ker f] = [f(G) : f(Ξ)]`.
* `Subgroup.index_sup_of_disjoint_ker`: the displayed formula.
-/

public section

namespace Subgroup

variable {G M : Type*} [Group G] [Group M]

/-- **Adjoining a normal subgroup that meets `K` trivially preserves indices in `K`**: for
`V ≤ K` and a normal subgroup `N` with `K ⊓ N = 1`, `[K ⊔ N : V ⊔ N] = [K : V]`. -/
@[to_additive /-- **Adjoining a normal additive subgroup that meets `K` trivially preserves
indices in `K`**: for `V ≤ K` and a normal additive subgroup `N` with `K ⊓ N = 0`,
`[K ⊔ N : V ⊔ N] = [K : V]`. -/]
theorem relIndex_sup_sup_of_disjoint {V K N : Subgroup G} [N.Normal] (hVK : V ≤ K)
    (hKN : Disjoint K N) : (V ⊔ N).relIndex (K ⊔ N) = V.relIndex K := by
  -- Pass to `G ⧸ N`, on which `K` embeds because it meets `N` trivially.
  set q := QuotientGroup.mk' N
  have hinj : Function.Injective (q.comp K.subtype) := by
    refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
    have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).1 hx
    exact Subtype.ext (hKN.le_bot ⟨x.property, hxN⟩)
  have hV : (V.subgroupOf K).map (q.comp K.subtype) = V.map q := by
    rw [← map_map, subgroupOf_map_subtype, inf_of_le_left hVK]
  have hK : (⊤ : Subgroup K).map (q.comp K.subtype) = K.map q := by
    rw [← map_map, ← MonoidHom.range_eq_map, range_subtype]
  have h := relIndex_map_map_of_injective (V.subgroupOf K) ⊤ hinj
  rw [hV, hK, relIndex_top_right, relIndex_map_map, QuotientGroup.ker_mk'] at h
  exact h

/-- **The preimage of the image of a subgroup**: `ker f ⊔ Ξ` has index `[f(G) : f(Ξ)]` in `G`. -/
@[to_additive /-- **The preimage of the image of an additive subgroup**: `ker f ⊔ Ξ` has index
`[f(G) : f(Ξ)]` in `G`. -/]
theorem index_sup_ker (f : G →* M) (Ξ : Subgroup G) :
    (Ξ ⊔ f.ker).index = (Ξ.map f).relIndex f.range := by
  rw [← comap_map_eq, index_comap]

/-- **Index of `V ⊔ Ξ` for a subgroup `Ξ` meeting a kernel trivially**: if `Ξ` is normal and meets
`ker f` trivially and `V ≤ ker f`, then `[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`. -/
@[to_additive /-- **Index of `V ⊔ Ξ` for an additive subgroup `Ξ` meeting a kernel trivially**:
if `Ξ` is normal and meets `ker f` trivially and `V ≤ ker f`, then
`[G : V ⊔ Ξ] = [ker f : V] · [f(G) : f(Ξ)]`. -/]
theorem index_sup_of_disjoint_ker (f : G →* M) {V Ξ : Subgroup G} [Ξ.Normal] (hV : V ≤ f.ker)
    (hΞ : Disjoint Ξ f.ker) :
    (V ⊔ Ξ).index = V.relIndex f.ker * (Ξ.map f).relIndex f.range := by
  rw [← relIndex_mul_index (sup_le_sup_right hV Ξ), relIndex_sup_sup_of_disjoint hV hΞ.symm,
    sup_comm f.ker, index_sup_ker]

end Subgroup
