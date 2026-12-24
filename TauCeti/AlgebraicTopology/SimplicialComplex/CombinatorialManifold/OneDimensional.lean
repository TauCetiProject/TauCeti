/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary

/-!
# Combinatorial one-manifolds and vertex valence

A combinatorial `1`-manifold is a graph in which every vertex lies on one or two edges. The
link of a vertex `v` in a precomplex of dimension at most one is the discrete complex on the
neighbours of `v`, the vertices `w ≠ v` with `{v, w}` a face. A combinatorial `0`-ball is a single
vertex and a combinatorial `0`-sphere is two distinct vertices
(`isCombinatorialBall_zero_iff`, `isCombinatorialSphere_zero_iff`), so the link condition in
dimension one is a valence condition: every vertex has exactly one or exactly two neighbours.
The vertices with one neighbour are the boundary vertices and those with two neighbours are the
interior vertices.

In particular an isolated vertex (void link) and a vertex on three edges (a three-point link)
both violate the condition, while no finiteness of the complex is assumed.

## Main results

* `PreAbstractSimplicialComplex.singleton_mem_link_singleton_iff`: `{w}` lies in the link of
  `{v}` exactly when `w ≠ v` and `{v, w}` is a face.
* `PreAbstractSimplicialComplex.isCombinatorialManifold_one_iff`: `K` is a combinatorial
  `1`-manifold if and only if it has dimension at most one and every vertex has one or two
  neighbours.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.singleton_mem_manifoldBoundary_iff_ncard`
  and `PreAbstractSimplicialComplex.IsCombinatorialManifold.singleton_notMem_manifoldBoundary_iff`:
  in a combinatorial `1`-manifold, the boundary vertices are those with one neighbour and the
  interior vertices those with two.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Definition 2.13 (the link).
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}

/-- A singleton `{w}` belongs to the link of the vertex `v` exactly when `w ≠ v` and the edge
`{v, w}` is a face. -/
theorem singleton_mem_link_singleton_iff {w : ι} :
    ({w} : Finset ι) ∈ link K {v} ↔ w ≠ v ∧ ({v, w} : Finset ι) ∈ K := by
  rw [mem_link_nonempty, Finset.disjoint_singleton, union_comm, ← insert_eq]
  exact ⟨fun h => h.2, fun h => ⟨singleton_nonempty w, h⟩⟩

/-- In a precomplex of dimension at most one, every face of a vertex link is a singleton. -/
theorem dimension_link_singleton_le_zero (hK : dimension K ≤ 1) :
    dimension (link K {v}) ≤ 0 := by
  refine dimension_le_zero_iff.mpr fun ρ hρ => ?_
  obtain ⟨⟨w, hw⟩, hdis, hρK⟩ := mem_link_nonempty.mp hρ
  have hcard : ((ρ ∪ {v}).card - 1 : ℕ) ≤ 1 := by
    exact_mod_cast dimension_le_iff.mp hK _ hρK
  rw [card_union_of_disjoint hdis, card_singleton] at hcard
  exact ⟨w, eq_singleton_iff_unique_mem.mpr
    ⟨hw, fun u hu => card_le_one.mp (by omega) u hu w hw⟩⟩

omit [DecidableEq ι] in
/-- Two precomplexes of dimension at most zero are equal exactly when they have the same
vertices. -/
private theorem eq_iff_of_dimension_le_zero {L L' : PreAbstractSimplicialComplex ι}
    (hL : dimension L ≤ 0) (hL' : dimension L' ≤ 0) :
    L = L' ↔ ∀ u, ({u} : Finset ι) ∈ L ↔ ({u} : Finset ι) ∈ L' := by
  refine ⟨fun h u => h ▸ Iff.rfl, fun h => ?_⟩
  ext ρ
  refine ⟨fun hρ => ?_, fun hρ => ?_⟩
  · obtain ⟨u, rfl⟩ := dimension_le_zero_iff.mp hL ρ hρ
    exact (h u).mp hρ
  · obtain ⟨u, rfl⟩ := dimension_le_zero_iff.mp hL' ρ hρ
    exact (h u).mpr hρ

/-- Every vertex of a face of the link of `v` is a neighbour of `v`. -/
theorem ne_and_pair_mem_of_mem_link_singleton {ρ : Finset ι} (hρ : ρ ∈ link K {v}) {u : ι}
    (hu : u ∈ ρ) : u ≠ v ∧ ({v, u} : Finset ι) ∈ K := by
  obtain ⟨-, hdis, hρK⟩ := mem_link_nonempty.mp hρ
  refine ⟨fun h => disjoint_left.mp hdis hu (mem_singleton.mpr h), ?_⟩
  refine (K.isRelLowerSet_faces hρK).2 (insert_subset_iff.mpr ⟨?_, ?_⟩) (insert_nonempty v {u})
  · exact mem_union_right ρ (mem_singleton_self v)
  · exact singleton_subset_iff.mpr (mem_union_left {v} hu)

/-- The link of `v` is a combinatorial `0`-ball exactly when `v` has exactly one neighbour. No
bound on the dimension is needed: with a single neighbour `w`, every face through `v` lies in
`{v, w}`. -/
theorem isCombinatorialBall_link_singleton_zero_iff :
    IsCombinatorialBall (link K {v}) 0 ↔
      {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 1 := by
  rw [isCombinatorialBall_zero_iff, Set.ncard_eq_one]
  refine exists_congr fun a => ⟨fun h => Set.ext fun u => ?_, fun h => ?_⟩
  · rw [Set.mem_ofPred_eq, ← singleton_mem_link_singleton_iff, h, singleton_mem_simplex,
      mem_singleton, Set.mem_singleton_iff]
  · have hN {u : ι} : (u ≠ v ∧ ({v, u} : Finset ι) ∈ K) ↔ u = a := by
      rw [← Set.mem_singleton_iff, ← h, Set.mem_ofPred_eq]
    ext ρ
    rw [mem_faces, mem_faces, mem_simplex]
    refine ⟨fun hρ => ⟨(mem_link_nonempty.mp hρ).1, fun u hu => mem_singleton.mpr
      (hN.mp (ne_and_pair_mem_of_mem_link_singleton hρ hu))⟩, fun ⟨hne, hsub⟩ => ?_⟩
    rw [hne.subset_singleton_iff.mp hsub]
    exact singleton_mem_link_singleton_iff.mpr (hN.mpr rfl)

/-- In a precomplex of dimension at most one, the link of `v` is a combinatorial `0`-sphere
exactly when `v` has exactly two neighbours. -/
theorem isCombinatorialSphere_link_singleton_zero_iff (hK : dimension K ≤ 1) :
    IsCombinatorialSphere (link K {v}) 0 ↔
      {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 2 := by
  rw [isCombinatorialSphere_zero_iff, Set.ncard_eq_two]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun hab => ?_
  have hmem (ρ : Finset ι) : ρ ∈ simplexBoundary {a, b} ↔ ρ = {a} ∨ ρ = {b} := by
    rw [← mem_faces, faces_simplexBoundary_pair hab, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  have hbd : dimension (simplexBoundary {a, b}) ≤ 0 :=
    dimension_le_zero_iff.mpr fun ρ hρ => ((hmem ρ).mp hρ).elim (⟨a, ·⟩) (⟨b, ·⟩)
  rw [eq_iff_of_dimension_le_zero (dimension_link_singleton_le_zero hK) hbd]
  simp only [singleton_mem_link_singleton_iff, hmem, singleton_inj, Set.ext_iff,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Combinatorial one-manifolds by valence.** A precomplex is a combinatorial `1`-manifold if
and only if it has dimension at most one and every vertex `v` has exactly one or exactly two
neighbours `w ≠ v` with `{v, w}` a face. -/
theorem isCombinatorialManifold_one_iff :
    IsCombinatorialManifold K 1 ↔ dimension K ≤ 1 ∧ ∀ ⦃v : ι⦄, ({v} : Finset ι) ∈ K →
      {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 1 ∨
        {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 2 := by
  refine ⟨fun h => ?_, fun ⟨hK, h⟩ => ?_⟩
  · have hK : dimension K ≤ 1 := by exact_mod_cast h.dimension_le
    refine ⟨hK, fun v hv => ?_⟩
    rcases isCombinatorialManifold_succ_iff.mp h hv with hs | hb
    · exact Or.inr ((isCombinatorialSphere_link_singleton_zero_iff hK).mp hs)
    · exact Or.inl (isCombinatorialBall_link_singleton_zero_iff.mp hb)
  · refine isCombinatorialManifold_succ_iff.mpr fun v hv => ?_
    rcases h hv with h1 | h2
    · exact Or.inr (isCombinatorialBall_link_singleton_zero_iff.mpr h1)
    · exact Or.inl ((isCombinatorialSphere_link_singleton_zero_iff hK).mpr h2)

/-- In a combinatorial `1`-manifold, a vertex lies in the boundary exactly when it has exactly
one neighbour. -/
theorem IsCombinatorialManifold.singleton_mem_manifoldBoundary_iff_ncard
    (hK : IsCombinatorialManifold K 1) :
    ({v} : Finset ι) ∈ manifoldBoundary K ↔
      {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 1 := by
  rw [hK.singleton_mem_manifoldBoundary_iff,
    isCombinatorialBall_link_singleton_zero_iff]

/-- In a combinatorial `1`-manifold, a vertex of `K` avoids the boundary exactly when it has
exactly two neighbours. -/
theorem IsCombinatorialManifold.singleton_notMem_manifoldBoundary_iff
    (hK : IsCombinatorialManifold K 1) (hv : ({v} : Finset ι) ∈ K) :
    ({v} : Finset ι) ∉ manifoldBoundary K ↔
      {w | w ≠ v ∧ ({v, w} : Finset ι) ∈ K}.ncard = 2 := by
  rw [hK.notMem_manifoldBoundary_iff hv (by simp), card_singleton,
    isCombinatorialSphere_link_singleton_zero_iff (isCombinatorialManifold_one_iff.mp hK).1]

end PreAbstractSimplicialComplex
