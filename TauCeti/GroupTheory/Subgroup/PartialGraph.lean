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
  ext x
  rw [partialGraph, mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(k, φ k), mem_graph.mpr rfl, rfl⟩
  · rintro ⟨⟨k, h⟩, hk, rfl⟩
    exact ⟨k, Prod.ext rfl (mem_graph.mp hk)⟩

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
  rw [partialGraph, ← range_comp]
  -- The first projection of the paired homomorphism reduces to the inclusion.
  exact K.range_subtype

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
    let e := MonoidHom.ofInjective hp
    let φ := ((MonoidHom.snd G H).comp S.subtype).comp e.symm.toMonoidHom
    refine ⟨p.range, φ, ?_⟩
    ext x
    rw [MonoidHom.partialGraph, MonoidHom.mem_range]
    constructor
    · intro hx
      refine ⟨e ⟨x, hx⟩, Prod.ext rfl ?_⟩
      simp [φ]
    · rintro ⟨k, rfl⟩
      have he : (e.symm k).val = (p.range.subtype.prod φ) k :=
        Prod.ext (MonoidHom.apply_ofInjective_symm hp k) rfl
      exact he ▸ (e.symm k).property
