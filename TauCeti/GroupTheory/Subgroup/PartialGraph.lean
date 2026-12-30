/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Graph

/-!
# Graphs over subgroups

For a homomorphism on a subgroup of `G`, its graph in the ambient product `G × H`
is the image of Mathlib's `MonoidHom.graph` under the inclusion of the first factor.
These are exactly the subgroups meeting the second factor trivially. They occur as
point stabilizers in right-free bisets.
-/

public section

variable {G H : Type*} [Group G] [Group H] {K : Subgroup G}

namespace MonoidHom

/-- The graph of a homomorphism on a subgroup, inside the ambient product. -/
def partialGraph (φ : K →* H) : Subgroup (G × H) :=
  (K.subtype.prod φ).range

/-- Description as the image of the ordinary graph. -/
theorem partialGraph_eq_map_graph (φ : K →* H) :
    φ.partialGraph = φ.graph.map (K.subtype.prodMap (MonoidHom.id H)) := by
  rw [partialGraph, graph_eq_range_prod, ← range_comp, prod_comp_prodMap,
    comp_id, id_comp]

/-- Membership records both the domain condition and the value. -/
@[simp]
theorem mem_partialGraph_iff {φ : K →* H} {x : G × H} :
    x ∈ φ.partialGraph ↔ ∃ hx : x.1 ∈ K, φ ⟨x.1, hx⟩ = x.2 := by
  rw [partialGraph, mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.property, rfl⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨_, hx⟩, Prod.ext rfl h⟩

/-- Only the identity in the second factor belongs to a graph. -/
@[simp high]
theorem one_mk_mem_partialGraph_iff {φ : K →* H} {h : H} :
    ((1 : G), h) ∈ φ.partialGraph ↔ h = 1 := by
  constructor
  · intro hm
    obtain ⟨_, he⟩ := mem_partialGraph_iff.mp hm
    exact he.symm.trans (map_one φ)
  · rintro rfl
    exact φ.partialGraph.one_mem

/-- The graph recovers the domain by projection. -/
@[simp]
theorem map_fst_partialGraph (φ : K →* H) :
    φ.partialGraph.map (fst G H) = K := by
  rw [partialGraph, ← range_comp, fst_comp_prod, K.range_subtype]

/-- The graph determines the homomorphism on its domain. -/
theorem partialGraph_injective : Function.Injective (partialGraph (K := K) (H := H)) := by
  intro φ ψ h
  ext k
  have hm : (k.val, φ k) ∈ ψ.partialGraph := h ▸ mem_partialGraph_iff.mpr ⟨k.property, rfl⟩
  obtain ⟨_, he⟩ := mem_partialGraph_iff.mp hm
  exact he.symm

end MonoidHom

/-- A subgroup of a product is the graph of a homomorphism on a subgroup of the
first factor exactly when its intersection with the second factor is trivial. -/
theorem Subgroup.exists_eq_partialGraph_iff (S : Subgroup (G × H)) :
    (∃ (K : Subgroup G) (φ : K →* H), S = φ.partialGraph) ↔
      ∀ h : H, ((1 : G), h) ∈ S → h = 1 := by
  constructor
  · rintro ⟨K, φ, rfl⟩ h hh
    exact MonoidHom.one_mk_mem_partialGraph_iff.mp hh
  · intro hs
    let p := (MonoidHom.fst G H).comp S.subtype
    have hp : Function.Injective p := by
      rw [injective_iff_map_eq_one]
      rintro ⟨⟨g, h⟩, hg⟩ (he : g = 1)
      subst g
      exact Subtype.ext (Prod.ext rfl (hs h hg))
    let f := p.rangeRestrict.prod ((MonoidHom.snd G H).comp S.subtype)
    obtain ⟨φ, hφ⟩ := MonoidHom.exists_range_eq_graph (f := f) p.rangeRestrict_surjective
      fun a b hab ↦ congrArg (fun x ↦ (f x).2) (hp (congrArg Subtype.val hab))
    refine ⟨p.range, φ, ?_⟩
    dsimp only [f] at hφ
    rw [MonoidHom.partialGraph_eq_map_graph, ← hφ, ← MonoidHom.range_comp,
      MonoidHom.prod_comp_prodMap, MonoidHom.subtype_comp_rangeRestrict,
      MonoidHom.id_comp, MonoidHom.prod_unique, S.range_subtype]
