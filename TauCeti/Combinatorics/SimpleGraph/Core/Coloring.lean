/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.OddCycle
public import TauCeti.Combinatorics.SimpleGraph.Core

/-!
# Cores, colourings and cliques

This file relates cores and core retracts to colourings and cliques. A core retract of `G` is
homomorphically equivalent to `G`, so it has the same chromatic number and clique number. A clique
`s` of a graph that is colourable with `#s` colours is a core retract; in particular a bipartite
graph with an edge retracts onto that edge, and a graph without edges onto any single vertex. A
graph that is not `n`-colourable while each vertex-deleted subgraph is `n`-colourable is a core,
since a non-surjective endomorphism would map it into a vertex-deleted subgraph. This makes every
odd cycle a core, while an even cycle of length at least `4` folds onto an edge.

## Main results

* `SimpleGraph.IsCoreRetract.chromaticNumber_induce`, `SimpleGraph.IsCoreRetract.cliqueNum_induce`:
  a core retract has the chromatic number and the clique number of the graph;
* `SimpleGraph.IsClique.isCoreRetract`: a clique `s` of a graph colourable with `#s` colours is a
  core retract;
* `SimpleGraph.Adj.isCoreRetract_pair`: the two ends of an edge of a bipartite graph form a core
  retract;
* `SimpleGraph.isCoreRetract_bot_singleton`: each vertex of a graph without edges is a core
  retract;
* `SimpleGraph.IsCore.eq_or_eq_of_colorable_two`: a bipartite core with an edge has no vertex
  besides the two ends of that edge;
* `SimpleGraph.isCore_of_not_colorable_of_colorable_induce`: a finite graph that is not
  `n`-colourable, while each of its vertex-deleted subgraphs is, is a core;
* `SimpleGraph.isCore_cycleGraph_iff`: the cycle graph on `n` vertices is a core exactly when `n`
  is odd or `n ≤ 2`;
* `SimpleGraph.IsOddCycle.isCore`: an odd cycle is a core.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207,
  Springer, 2001, §6.2, pp. 104–105.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Invariants of core retracts -/

/-- A core retract of `G` has the chromatic number of `G`. -/
theorem IsCoreRetract.chromaticNumber_induce {s : Finset V} (hs : G.IsCoreRetract s) :
    (G.induce (s : Set V)).chromaticNumber = G.chromaticNumber :=
  let ⟨r⟩ := hs.nonempty_hom
  le_antisymm (chromaticNumber_mono_of_hom (Embedding.induce (s : Set V)).toHom)
    (chromaticNumber_mono_of_hom r)

/-- A core retract of `G` has the clique number of `G`. -/
theorem IsCoreRetract.cliqueNum_induce {s : Finset V} (hs : G.IsCoreRetract s) :
    (G.induce (s : Set V)).cliqueNum = G.cliqueNum := by
  obtain ⟨r⟩ := hs.nonempty_hom
  have hfree : (G.induce (s : Set V)).CliqueFree (#s + 1) := cliqueFree_of_card_lt (by simp)
  exact le_antisymm ((Embedding.induce (s : Set V)).toHom.cliqueNum_le ⟨_, hfree.of_hom r⟩)
    (r.cliqueNum_le ⟨_, hfree⟩)

/-! ### Cliques as core retracts -/

/-- A clique `s` of a graph that is colourable with `#s` colours is a core retract: the induced
subgraph on `s` is complete, and a colouring with `#s` colours is a homomorphism onto it. -/
theorem IsClique.isCoreRetract {s : Finset V} (hs : G.IsClique (s : Set V))
    (h : G.Colorable #s) : G.IsCoreRetract s := by
  have hcore : (G.induce (s : Set V)).IsCore := by
    rw [induce_eq_top.mpr hs]
    exact isCore_top
  obtain ⟨C⟩ := h
  let e : Fin #s ≃ (s : Set V) := s.equivFin.symm
  refine hcore.isCoreRetract ⟨fun x => e (C x), fun {x y} hxy => ?_⟩
  exact hs (e (C x)).property (e (C y)).property fun heq =>
    C.valid hxy (e.injective (Subtype.ext heq))

/-- The two ends of an edge of a bipartite graph form a core retract. -/
theorem Adj.isCoreRetract_pair [DecidableEq V] {u v : V} (huv : G.Adj u v) (h : G.Colorable 2) :
    G.IsCoreRetract {u, v} := by
  refine IsClique.isCoreRetract ?_ (by rwa [card_pair huv.ne])
  rw [coe_pair]
  exact isClique_pair.mpr fun _ => huv

/-- Each vertex of a graph without edges is a core retract. -/
theorem isCoreRetract_bot_singleton (x : V) : (⊥ : SimpleGraph V).IsCoreRetract {x} :=
  IsClique.isCoreRetract (by simp) (by rw [card_singleton, colorable_one_iff])

/-- A bipartite core with an edge `uv` has no vertex besides `u` and `v`. -/
theorem IsCore.eq_or_eq_of_colorable_two (hG : G.IsCore) (h : G.Colorable 2) {u v : V}
    (huv : G.Adj u v) (w : V) : w = u ∨ w = v := by
  classical
  obtain ⟨r⟩ := (huv.isCoreRetract_pair h).nonempty_hom
  have hw : w ∈ (({u, v} : Finset V) : Set V) := hG.eq_univ_of_hom r ▸ Set.mem_univ w
  simpa using hw

/-! ### Critical graphs and cycles -/

/-- A finite graph that is not `n`-colourable, while each of its vertex-deleted subgraphs is
`n`-colourable, is a core: an endomorphism missing a vertex `v` would map the graph into the
subgraph induced on the other vertices and so `n`-colour it. -/
theorem isCore_of_not_colorable_of_colorable_induce [Finite V] {n : ℕ} (hn : ¬G.Colorable n)
    (h : ∀ v, (G.induce {v}ᶜ).Colorable n) : G.IsCore := isCore_iff.mpr fun f => by
  refine Finite.surjective_iff_bijective.mp fun v => ?_
  by_contra! hv
  obtain ⟨C⟩ := h v
  exact hn ⟨Coloring.mk (fun x => C ⟨f x, hv x⟩) fun hxy => C.valid (f.map_adj hxy)⟩

/-- In `Fin (m + 1)`, if `x = y + 1` and `x ≠ v`, then going from `y` to `x` adds one to the
distance from `v` measured forwards. -/
private theorem val_sub_eq_val_sub_add_one {m : ℕ} {x y v : Fin (m + 1)} (hxy : x = y + 1)
    (hx : x ≠ v) : (x - v).val = (y - v).val + 1 := by
  have h : x - v = y - v + 1 := by rw [hxy, add_sub_right_comm]
  rw [h, Fin.val_add_one]
  split_ifs with hl
  · exact absurd (sub_eq_zero.mp (h.trans (by rw [hl, Fin.last_add_one]))) hx
  · rfl

/-- Deleting a vertex `v` from a cycle graph leaves a bipartite graph: colour each remaining vertex
`x` by the parity of `x - v`. -/
theorem colorable_induce_compl_singleton_cycleGraph {n : ℕ} (v : Fin n) :
    ((cycleGraph n).induce {v}ᶜ).Colorable 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := v.pos; omega⟩
  -- Adjacent vertices other than `v` have consecutive forward distances from `v`.
  have key {x y : Fin (m + 1)} (hxy : x = y + 1) (hx : x ≠ v) :
      (x - v).val % 2 ≠ (y - v).val % 2 := by
    rw [val_sub_eq_val_sub_add_one hxy hx]
    omega
  refine ⟨Coloring.mk (fun x => ⟨(x.val - v).val % 2, Nat.mod_lt _ two_pos⟩) fun {x y} hxy => ?_⟩
  rw [comap_adj, Function.Embedding.subtype_apply] at hxy
  rw [ne_eq, Fin.mk.injEq]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with h | h
  · exact (key h y.property).symm
  · exact key h x.property

/-- The cycle graph on an odd number of vertices is a core. -/
theorem isCore_cycleGraph_of_odd {n : ℕ} (hn : Odd n) : (cycleGraph n).IsCore := by
  rcases le_or_gt n 3 with h3 | h3
  · rw [cycleGraph_eq_top_iff.mpr h3]
    exact isCore_top
  refine isCore_of_not_colorable_of_colorable_induce (n := 2) (fun h => ?_)
    colorable_induce_compl_singleton_cycleGraph
  have h₂ := h.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd n (by omega) hn] at h₂
  exact absurd h₂ (by decide)

/-- The cycle graph on an even number `n ≥ 4` of vertices is not a core: it is bipartite, so it
folds onto an edge. -/
theorem not_isCore_cycleGraph_of_even {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    ¬(cycleGraph n).IsCore := fun h => by
  have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [cycleGraph_adj', Fin.sub_val_of_le]
  have h2 := h.eq_or_eq_of_colorable_two (IsBipartite.cycleGraph_of_even hn) hadj ⟨2, by omega⟩
  simp [Fin.ext_iff] at h2

/-- The cycle graph on `n` vertices is a core exactly when `n` is odd or `n ≤ 2`. -/
theorem isCore_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsCore ↔ Odd n ∨ n ≤ 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hn
    obtain ⟨k, rfl⟩ := hn.1
    exact not_isCore_cycleGraph_of_even ⟨k, rfl⟩ (by omega) h
  · rintro (hn | hn)
    · exact isCore_cycleGraph_of_odd hn
    · rw [cycleGraph_eq_top_iff.mpr (by omega)]
      exact isCore_top

/-- An odd cycle is a core. -/
theorem IsOddCycle.isCore (h : G.IsOddCycle) : G.IsCore := by
  obtain ⟨n, -, hn, ⟨e⟩⟩ := isOddCycle_iff.mp h
  exact (isCore_cycleGraph_of_odd hn).of_iso e.symm

end SimpleGraph
