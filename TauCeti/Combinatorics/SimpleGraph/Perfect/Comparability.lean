/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Order.KrullDimension
import TauCeti.Order.Dilworth.Basic

/-!
# Comparability graphs are perfect

A *comparability graph* (`SimpleGraph.IsComparabilityGraph`) is a graph whose edges join exactly
the pairs of distinct vertices that are comparable in some strict partial order on the vertices;
equivalently, `G = SimpleGraph.fromRel r` for a strict order `r`, which is then a transitive
orientation of `G`. In such a graph the cliques are the chains of `r` and the independent sets are
its antichains (`SimpleGraph.isClique_fromRel_iff`, `SimpleGraph.isIndepSet_fromRel_iff`).

Both a comparability graph and its complement are perfect.

* For the graph itself, colour each vertex by its height (Mathlib's `Order.height` for the
  partial order `partialOrderOfSO r`), the length of a longest strictly increasing series ending
  there, as in Mirsky's dual of Dilworth's theorem. Comparable vertices have different heights,
  and a series ending at a vertex is a clique, so the heights are smaller than the clique number.
* For the complement, cliques are antichains and independent sets are chains. Dilworth's theorem
  (`Finset.exists_isAntichain_chainPartition`) covers the vertices by as many chains as some
  antichain has elements, so colouring each vertex by a chain containing it uses no more colours
  than the clique number of the complement.

Bipartite graphs and complete graphs are comparability graphs, and an odd cycle on at least five
vertices is not one, since it is not perfect. So a cycle graph is a comparability graph exactly
when it is perfect.

## Main definitions

* `SimpleGraph.IsComparabilityGraph G`: `G = SimpleGraph.fromRel r` for a strict order `r`.

## Main results

* `SimpleGraph.IsComparabilityGraph.isPerfect`: every comparability graph is perfect.
* `SimpleGraph.IsComparabilityGraph.isPerfect_compl`: the complement of every comparability graph
  is perfect.
* `SimpleGraph.IsComparabilityGraph.of_isIndContained`, `SimpleGraph.IsComparabilityGraph.induce`,
  `SimpleGraph.Iso.isComparabilityGraph_iff`: the class is closed under induced subgraphs and
  isomorphism.
* `SimpleGraph.IsBipartite.isComparabilityGraph`, `SimpleGraph.isComparabilityGraph_top`,
  `SimpleGraph.isComparabilityGraph_cycleGraph_iff`: bipartite and complete graphs are comparability
  graphs, and `cycleGraph n` is one exactly when `n` is even or `n ≤ 3`.
* `SimpleGraph.isClique_fromRel_iff`, `SimpleGraph.isIndepSet_fromRel_iff`: the cliques and
  independent sets of `SimpleGraph.fromRel r` are the chains and antichains of `r`.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Section 5.5 and
  Chapter 5, Exercise 43.
* L. Mirsky, *A dual of Dilworth's decomposition theorem*, Amer. Math. Monthly **78** (1971),
  876–877.
* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. **51**
  (1950), 161–166.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : V → V → Prop} {s : Set V}

/-- A set of vertices is a clique in the graph of a relation exactly when it is a chain of the
relation. -/
theorem isClique_fromRel_iff : (fromRel r).IsClique s ↔ IsChain r s := by
  rw [isClique_iff]
  exact ⟨fun h _ ha _ hb hab ↦ ((fromRel_adj ..).1 (h ha hb hab)).2,
    fun h _ ha _ hb hab ↦ (fromRel_adj ..).2 ⟨hab, h ha hb hab⟩⟩

/-- A set of vertices is independent in the graph of a relation exactly when it is an antichain
of the relation. -/
theorem isIndepSet_fromRel_iff : (fromRel r).IsIndepSet s ↔ IsAntichain r s := by
  rw [isIndepSet_iff]
  refine ⟨fun h _ ha _ hb hab hr ↦ h ha hb hab ((fromRel_adj ..).2 ⟨hab, .inl hr⟩),
    fun h _ ha _ hb hab hadj ↦ ?_⟩
  obtain ⟨-, hr | hr⟩ := (fromRel_adj ..).1 hadj
  exacts [h ha hb hab hr, h hb ha hab.symm hr]

/-- A graph is a *comparability graph* when two distinct vertices are adjacent exactly when they
are comparable in some strict partial order on the vertices, that is, when the graph has a
transitive orientation. -/
def IsComparabilityGraph (G : SimpleGraph V) : Prop :=
  ∃ r : V → V → Prop, IsStrictOrder V r ∧ G = fromRel r

theorem isComparabilityGraph_def :
    G.IsComparabilityGraph ↔ ∃ r : V → V → Prop, IsStrictOrder V r ∧ G = fromRel r :=
  Iff.rfl

/-- The graph of the comparable pairs of a strict order is a comparability graph. -/
@[simp]
theorem isComparabilityGraph_fromRel (r : V → V → Prop) [IsStrictOrder V r] :
    (fromRel r).IsComparabilityGraph :=
  ⟨r, inferInstance, rfl⟩

/-- A graph contained as an induced subgraph in a comparability graph is a comparability graph:
the strict order pulls back along the embedding. -/
theorem IsComparabilityGraph.of_isIndContained (hG : G.IsComparabilityGraph) (h : H ⊴ G) :
    H.IsComparabilityGraph := by
  obtain ⟨f⟩ := h
  obtain ⟨r, hr, rfl⟩ := hG
  refine ⟨f ⁻¹'o r, inferInstance, ?_⟩
  ext a b
  simp only [← f.map_adj_iff, fromRel_adj, f.injective.ne_iff, Order.Preimage]

/-- Every induced subgraph of a comparability graph is a comparability graph. -/
theorem IsComparabilityGraph.induce (hG : G.IsComparabilityGraph) (s : Set V) :
    (G.induce s).IsComparabilityGraph :=
  hG.of_isIndContained (Embedding.induce s).isIndContained

/-- Being a comparability graph is invariant under graph isomorphism. -/
theorem Iso.isComparabilityGraph_iff (e : G ≃g H) :
    G.IsComparabilityGraph ↔ H.IsComparabilityGraph :=
  ⟨fun h ↦ h.of_isIndContained e.isIndContained', fun h ↦ h.of_isIndContained e.isIndContained⟩

/-- Complete graphs are comparability graphs: two distinct vertices are comparable in a
well-ordering of the vertices. -/
@[simp]
theorem isComparabilityGraph_top : (⊤ : SimpleGraph V).IsComparabilityGraph := by
  refine ⟨WellOrderingRel, inferInstance, ?_⟩
  ext a b
  simp only [top_adj, fromRel_adj, iff_self_and]
  exact fun hab ↦ (trichotomous_of WellOrderingRel a b).imp_right (·.resolve_left hab)

/-- Bipartite graphs are comparability graphs: orient every edge from the first colour class to
the second; no two arcs compose, so the orientation is transitive. -/
theorem IsBipartite.isComparabilityGraph (hG : G.IsBipartite) : G.IsComparabilityGraph := by
  obtain ⟨c⟩ := hG
  refine ⟨fun u v ↦ G.Adj u v ∧ c u < c v,
    { irrefl := fun u h ↦ h.2.false, trans := fun u v w huv hvw ↦ ?_ }, ?_⟩
  · exfalso
    have h₁ := huv.2
    have h₂ := hvw.2
    rw [Fin.lt_def] at h₁ h₂
    have := (c w).isLt
    omega
  · ext u v
    simp only [fromRel_adj]
    refine ⟨fun h ↦ ⟨h.ne, (lt_or_gt_of_ne (c.valid h)).imp (⟨h, ·⟩) (⟨h.symm, ·⟩)⟩, ?_⟩
    rintro ⟨-, h | h⟩
    exacts [h.1, h.1.symm]

/-- Graphs without edges are comparability graphs. -/
@[simp]
theorem isComparabilityGraph_bot : (⊥ : SimpleGraph V).IsComparabilityGraph :=
  (IsBipartite.bot V).isComparabilityGraph

/-! ### Comparability graphs are perfect -/

/-- A finite comparability graph can be coloured with as many colours as its clique number: colour
each vertex by its height in the strict order. -/
private theorem IsComparabilityGraph.colorable_cliqueNum [Finite V] (hG : G.IsComparabilityGraph) :
    G.Colorable G.cliqueNum := by
  classical
  obtain ⟨r, hr, rfl⟩ := hG
  let := partialOrderOfSO r
  -- a strictly increasing series is a clique, so it is shorter than the clique number
  have hlen (p : LTSeries V) : p.length < (fromRel r).cliqueNum := by
    have hc : (fromRel r).IsClique ((Finset.univ.image p : Finset V) : Set V) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, isClique_fromRel_iff]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact (lt_or_gt_of_ne fun h ↦ hij (congrArg p h)).imp (p.strictMono ·) (p.strictMono ·)
    have := hc.card_le_cliqueNum
    rw [Finset.card_image_of_injective _ p.strictMono.injective, Finset.card_univ,
      Fintype.card_fin] at this
    omega
  -- so every vertex has finite height, smaller than the clique number
  have hlt (x : V) : Order.height x < (fromRel r).cliqueNum := by
    have h₀ := hlen (RelSeries.singleton _ x)
    rw [RelSeries.singleton_length] at h₀
    refine (Order.height_le (n := ((fromRel r).cliqueNum - 1 : ℕ)) fun p _ ↦ ?_).trans_lt ?_
    · exact_mod_cast (by have := hlen p; omega : p.length ≤ (fromRel r).cliqueNum - 1)
    · exact_mod_cast (by omega : (fromRel r).cliqueNum - 1 < (fromRel r).cliqueNum)
  have hne (x : V) : Order.height x ≠ ⊤ := ((hlt x).trans (ENat.natCast_lt_top _)).ne
  -- comparable vertices have different heights; under `partialOrderOfSO r` the relation `<` is
  -- `r` by definition, which the type ascription below uses
  have hmono {u v : V} (h : r u v) : (Order.height u).toNat < (Order.height v).toNat := by
    have := Order.height_strictMono (h : u < v) (hne u).lt_top
    rwa [← ENat.natCast_toNat (hne u), ← ENat.natCast_toNat (hne v), Nat.cast_lt] at this
  refine ⟨Coloring.mk (fun x ↦ ⟨(Order.height x).toNat, ?_⟩) fun {u v} huv he ↦ ?_⟩
  · have := hlt x
    rwa [← ENat.natCast_toNat (hne x), Nat.cast_lt] at this
  · obtain ⟨-, h | h⟩ := (fromRel_adj ..).1 huv
    exacts [(hmono h).ne (congrArg Fin.val he), (hmono h).ne' (congrArg Fin.val he)]

/-- Every comparability graph is perfect. -/
theorem IsComparabilityGraph.isPerfect (hG : G.IsComparabilityGraph) : G.IsPerfect :=
  isPerfect_iff_forall_colorable.2 fun _ ↦ (hG.induce _).colorable_cliqueNum

/-- An odd cycle graph on at least five vertices is not a comparability graph. -/
theorem not_isComparabilityGraph_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬(cycleGraph n).IsComparabilityGraph :=
  fun h ↦ not_isPerfect_cycleGraph_of_odd hn hodd h.isPerfect

/-- A cycle graph is a comparability graph exactly when it has an even number of vertices or at
most three vertices. -/
theorem isComparabilityGraph_cycleGraph_iff {n : ℕ} :
    (cycleGraph n).IsComparabilityGraph ↔ Even n ∨ n ≤ 3 := by
  refine ⟨fun h ↦ isPerfect_cycleGraph_iff.1 h.isPerfect, ?_⟩
  rintro (h | h)
  · exact (IsBipartite.cycleGraph_of_even h).isComparabilityGraph
  · rw [cycleGraph_eq_top_iff.2 h]
    exact isComparabilityGraph_top

/-! ### Complements of comparability graphs are perfect -/

/-- The complement of a finite comparability graph can be coloured with as many colours as its
clique number: by Dilworth's theorem the vertices are covered by as many chains as some antichain
has elements, and the chains are independent in the complement while the antichain is a clique. -/
private theorem IsComparabilityGraph.colorable_cliqueNum_compl [Finite V]
    (hG : G.IsComparabilityGraph) : Gᶜ.Colorable Gᶜ.cliqueNum := by
  classical
  obtain ⟨r, hr, rfl⟩ := hG
  have := Fintype.ofFinite V
  obtain ⟨A, C, -, hA, hC, -, hcov, hcard⟩ :=
    (Finset.univ : Finset V).exists_isAntichain_chainPartition r
  have hmem (x : V) : ∃ c ∈ C, x ∈ c := by
    simpa using hcov.ge (Finset.mem_univ x)
  -- colour each vertex by a chain containing it
  let col : (fromRel r)ᶜ.Coloring C :=
    Coloring.mk (fun x ↦ ⟨(hmem x).choose, (hmem x).choose_spec.1⟩) fun {u v} huv heq ↦ by
      rw [compl_adj] at huv
      have hu := (hmem u).choose_spec.2
      have hv := (hmem v).choose_spec.2
      rw [Subtype.mk.injEq] at heq
      rw [heq] at hu
      exact huv.2 ((fromRel_adj ..).2
        ⟨huv.1, (hC _ (hmem v).choose_spec.1).2 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv.1⟩)
  have hAω : A.card ≤ (fromRel r)ᶜ.cliqueNum :=
    ((isClique_compl _).2 (isIndepSet_fromRel_iff.2 hA)).card_le_cliqueNum
  exact col.colorable.mono (by rw [Fintype.card_coe, ← hcard]; exact hAω)

/-- The complement of every comparability graph is perfect. -/
theorem IsComparabilityGraph.isPerfect_compl (hG : G.IsComparabilityGraph) : Gᶜ.IsPerfect := by
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  have : Gᶜ.induce (s : Set V) = (G.induce (s : Set V))ᶜ := by
    ext u v
    rw [induce_adj, compl_adj, compl_adj, induce_adj, ne_eq, ne_eq, Subtype.ext_iff]
  rw [this]
  exact (hG.induce _).colorable_cliqueNum_compl

end SimpleGraph
