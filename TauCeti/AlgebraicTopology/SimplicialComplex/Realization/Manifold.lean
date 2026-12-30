/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Chart
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Closure
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Data.Finset.Equiv
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart.Subset

/-!
# Simplicial complexes whose realization is a manifold

Let `K` be an abstract simplicial complex whose geometric realization is a topological manifold,
possibly with boundary or corners: it is charted on a model with corners over a real normed space
`E`. This file proves two restrictions on `K` that hold in every dimension. The complex may be
infinite, and it need not be a combinatorial manifold.

A maximal simplex has more than `dim E` vertices. Otherwise its open simplex, which is open in the
realization, would embed an open subset of the manifold in a space of smaller dimension. If
`dim E > 1`, then the link of every vertex is connected, because small neighbourhoods of the vertex
stay connected without the vertex.

## Main results

* `AbstractSimplicialComplex.finrank_lt_card_of_maximal`: a maximal simplex has more vertices than
  the dimension of the manifold.
* `AbstractSimplicialComplex.reachable_edgeGraph_link_singleton`: if the dimension is greater than
  one, any two vertices of the link of a vertex are joined by a walk in the link.
-/

public section

open Module Set Topology PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- If `v` and `w` are distinct vertices of a face, then every neighbourhood of the vertex `v`
contains a point different from `v` whose coordinate at `w` is nonzero. -/
private theorem exists_mem_ne_vertex {v w : ι} (hwv : w ≠ v) {s : Finset ι} (hs : s ∈ K)
    (hvs : v ∈ s) (hws : w ∈ s) {V : Set (Realization K)} (hV : V ∈ 𝓝 (vertex K v)) :
    ∃ x ∈ V, x ≠ vertex K v ∧ w ∈ x.val.support := by
  have hcl : vertex K v ∈ closure {x : Realization K | x.val.support = s} := by
    rw [closure_setOf_support_eq K ⟨s, hs⟩]
    exact (mem_range_faceInclusion_iff K _ _).2 (by simpa using hvs)
  obtain ⟨x, hxV, hx⟩ := mem_closure_iff_nhds.1 hcl V hV
  have hwx : w ∈ x.val.support := (show x.val.support = s from hx) ▸ hws
  refine ⟨x, hxV, ?_, hwx⟩
  rintro rfl
  rw [support_vertex, Finset.mem_singleton] at hwx
  exact hwv hwx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  [ChartedSpace H (Realization K)] (I : ModelWithCorners ℝ E H)

include I

/-- **A maximal simplex of a triangulated manifold has more vertices than the dimension of the
manifold.** Here the manifold may have boundary or corners. -/
theorem finrank_lt_card_of_maximal {s : Finset ι} (hs : Maximal (· ∈ K) s) :
    finrank ℝ E < s.card := by
  classical
  obtain ⟨φ, hφs, hφ⟩ := I.exists_openPartialHomeomorph_source_subset
    (K.isOpen_setOf_support_eq_of_maximal hs) (exists_support_eq hs.prop)
  obtain ⟨q, p, hp⟩ := s.embeddingOfNonempty (K.isRelLowerSet_faces hs.prop).1
  -- A point of the open simplex is determined by its coordinates at all vertices but `p 0`.
  have hinj : InjOn (fun (x : Realization K) (i : Fin q) ↦ x.val (p i.succ))
      {x | x.val.support = s} := fun x hx y hy hxy ↦
    Realization.eq_of_forall_apply_succ_eq (hp ▸ hx.subset) (hp ▸ hy.subset) (congrFun hxy)
  have hcont : Continuous fun (x : Realization K) (i : Fin q) ↦ x.val (p i.succ) :=
    continuous_pi fun i ↦ (continuous_apply _).comp (continuous_realization_coe K)
  have := φ.open_target.finrank_le_of_continuousOn_of_injOn
    (by rw [← φ.image_source_eq_target]; exact hφ.image _)
    (hcont.comp_continuousOn φ.continuousOn_symm)
    ((hinj.mono hφs).comp φ.symm.injOn φ.symm.mapsTo)
  rw [finrank_fin_fun] at this
  rw [← hp, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Vertex links in a triangulated manifold of dimension greater than one are connected**: any two
vertices of the link of a vertex are joined by a walk along edges of the link. Here the manifold may
have boundary or corners. -/
theorem reachable_edgeGraph_link_singleton [DecidableEq ι] (h : 1 < Module.rank ℝ E) {v a b : ι}
    (ha : {a} ∈ link K.toPreAbstractSimplicialComplex {v})
    (hb : {b} ∈ link K.toPreAbstractSimplicialComplex {v}) :
    (link K.toPreAbstractSimplicialComplex {v}).edgeGraph.Reachable a b := by
  set L := link K.toPreAbstractSimplicialComplex {v}
  by_contra hab
  -- Small neighbourhoods of the vertex `v` are connected without it.
  obtain ⟨V, hV, hVv, hVc⟩ := I.exists_mem_nhds_subset_isConnected_sdiff_singleton h
    ((K.isOpen_openStarRealization v).mem_nhds (x := vertex K v) (by simp))
  -- The points near `v` with a positive coordinate at a vertex joined to `a`, and the others.
  let A (P : ι → Prop) : Set (Realization K) := ⋃ w ∈ {w | w ≠ v ∧ P w}, K.openStarRealization w
  have hA (P : ι → Prop) : IsOpen (A P) :=
    isOpen_biUnion fun w _ ↦ K.isOpen_openStarRealization w
  have hmem {P : ι → Prop} {x : Realization K} :
      x ∈ A P ↔ ∃ w, (w ≠ v ∧ P w) ∧ w ∈ x.val.support := by
    simp only [A, mem_iUnion, exists_prop, mem_ofPred_eq,
      K.mem_openStarRealization_iff_mem_support]
  -- Both sets contain points arbitrarily close to `v`.
  have hne {P : ι → Prop} {w : ι} (hw : {w} ∈ L) (hP : P w) :
      (V \ {vertex K v} ∩ A P).Nonempty := by
    obtain ⟨-, hwv, hwK⟩ := mem_link_nonempty.1 hw
    replace hwv : w ≠ v := by simpa using hwv
    obtain ⟨x, hxV, hxv, hwx⟩ := exists_mem_ne_vertex hwv hwK (by simp) (by simp) hV
    exact ⟨x, ⟨hxV, hxv⟩, hmem.2 ⟨w, ⟨hwv, hP⟩, hwx⟩⟩
  obtain ⟨x, ⟨hxV, -⟩, hx1, hx2⟩ := hVc.isPreconnected (A (L.edgeGraph.Reachable a))
    (A fun w ↦ ¬ L.edgeGraph.Reachable a w) (hA _) (hA _) (fun x hx ↦ by
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ x.val.support, w ≠ v := by
        by_contra! h
        exact hx.2 (Realization.eq_vertex_of_support_eq K x (Finset.eq_singleton_iff_unique_mem.2
          ⟨(K.mem_openStarRealization_iff_mem_support).1 (hVv hx.1), h⟩))
      by_cases h : L.edgeGraph.Reachable a w
      exacts [.inl (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩), .inr (hmem.2 ⟨w, ⟨hwv, h⟩, hw⟩)])
    (hne ha .rfl) (hne hb hab)
  -- The support of a point in both sets gives an edge of the link between the two sets.
  obtain ⟨w, ⟨hwv, hw⟩, hwx⟩ := hmem.1 hx1
  obtain ⟨u, ⟨huv, hu⟩, hux⟩ := hmem.1 hx2
  have hvx := (K.mem_openStarRealization_iff_mem_support).1 (hVv hxV)
  refine hu (hw.trans (SimpleGraph.Adj.reachable ((edgeGraph_adj L w u).2 ⟨fun h ↦ hu (h ▸ hw),
    mem_link_nonempty.2 ⟨Finset.insert_nonempty _ _, by simp [hwv.symm, huv.symm], ?_⟩⟩)))
  exact (K.isRelLowerSet_faces (support_mem K x)).2 (by
    simp [Finset.insert_subset_iff, hwx, hux, hvx])
    ((Finset.insert_nonempty _ _).mono Finset.subset_union_left)

end AbstractSimplicialComplex
