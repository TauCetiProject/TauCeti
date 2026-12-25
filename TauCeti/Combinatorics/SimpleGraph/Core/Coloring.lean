/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.OddCycle
public import TauCeti.Combinatorics.SimpleGraph.Core.Basic
public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Cores, colourings and cliques

Homomorphically equivalent graphs have the same chromatic number and the same clique number. A
graph and its core retracts map homomorphically to each other, so they have the same chromatic
number and the same clique number. This file proves this, and uses colourings to decide which of
the simplest graphs are cores and to find core retracts.

* A graph that cannot be coloured with `n` colours, but can be after deleting any one vertex, is a
  core. Odd cycles are examples.
* A finite clique `s` is a core retract exactly when the graph can be coloured with `#s` colours.
  So the two ends of any edge of a bipartite graph form a core retract, and a single vertex is a
  core retract exactly when the graph has no edges. A core with such a clique has no vertex
  outside it.

It follows that the cycle graph on `n` vertices is a core exactly when `n` is odd or `n ≤ 2`. For
even `n ≥ 4` it folds onto an edge.

## Main results

* `SimpleGraph.chromaticNumber_eq_of_hom_of_hom`: homomorphically equivalent graphs have the same
  chromatic number;
* `SimpleGraph.IsCoreRetract.chromaticNumber_eq`, `SimpleGraph.IsCoreRetract.cliqueNum_eq`: a core
  retract has the chromatic number and the clique number of the graph;
* `SimpleGraph.IsClique.isCoreRetract_iff`: a finite clique `s` is a core retract exactly when the
  graph is `#s`-colourable;
* `SimpleGraph.IsBipartite.isCoreRetract_pair`: the two ends of an edge of a bipartite graph form
  a core retract;
* `SimpleGraph.isCoreRetract_singleton_iff`: a single vertex is a core retract exactly when the
  graph has no edges;
* `SimpleGraph.IsCore.coe_eq_univ_of_isClique`: a core with a clique `s` that is colourable with
  `#s` colours has no vertex outside `s`;
* `SimpleGraph.IsCore.eq_or_eq_of_colorable_two`: a bipartite core with an edge has no vertex
  besides the two ends of that edge;
* `SimpleGraph.isCore_of_forall_colorable_induce_compl`: a graph that is not `n`-colourable, but
  is after deleting any one vertex, is a core;
* `SimpleGraph.IsMinimalImperfect.isCore`, `SimpleGraph.IsOddCycle.isCore`: minimal imperfect
  graphs and odd cycles are cores;
* `SimpleGraph.isCore_cycleGraph_iff`: the cycle graph on `n` vertices is a core exactly when
  `n ≤ 2` or `n` is odd;
* `SimpleGraph.isCore_cycleGraph_of_odd`, `SimpleGraph.not_isCore_cycleGraph_of_even`: odd cycle
  graphs are cores, and even ones on at least `4` vertices are not.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207,
  Springer, 2001, §6.2, pp. 104–105.
-/

public section

open Finset

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-! ### The invariants of homomorphic equivalence and of a core retract -/

/-- Homomorphically equivalent graphs have the same chromatic number. -/
theorem chromaticNumber_eq_of_hom_of_hom {W : Type*} {H : SimpleGraph W} (f : G →g H)
    (g : H →g G) : G.chromaticNumber = H.chromaticNumber :=
  (chromaticNumber_mono_of_hom f).antisymm (chromaticNumber_mono_of_hom g)

/-- A core retract has the chromatic number of the graph. -/
theorem IsCoreRetract.chromaticNumber_eq {s : Finset V} (hs : G.IsCoreRetract s) :
    (G.induce (s : Set V)).chromaticNumber = G.chromaticNumber :=
  let ⟨r⟩ := hs.nonempty_hom
  chromaticNumber_eq_of_hom_of_hom (Embedding.induce (G := G) (s : Set V)).toHom r

/-- A core retract has the clique number of the graph. -/
theorem IsCoreRetract.cliqueNum_eq {s : Finset V} (hs : G.IsCoreRetract s) :
    (G.induce (s : Set V)).cliqueNum = G.cliqueNum :=
  let ⟨r⟩ := hs.nonempty_hom
  cliqueNum_eq_of_hom_of_hom (Embedding.induce (G := G) (s : Set V)).toHom r

/-! ### Cliques as core retracts -/

/-- A finite clique `s` is a core retract exactly when the graph can be coloured with as many
colours as `s` has vertices. -/
theorem IsClique.isCoreRetract_iff {s : Finset V} (hs : G.IsClique (s : Set V)) :
    G.IsCoreRetract s ↔ G.Colorable #s := by
  have htop : G.induce (s : Set V) = ⊤ := induce_eq_top.2 hs
  refine ⟨fun h ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · obtain ⟨r⟩ := h.nonempty_hom
    rw [htop] at r
    simpa using Coloring.colorable r
  · refine IsCore.isCoreRetract (htop ▸ isCore_top) ?_
    rw [htop]
    exact G.recolorOfEquiv s.equivFin.symm C

/-- The two ends of an edge of a bipartite graph form a core retract. -/
theorem IsBipartite.isCoreRetract_pair [DecidableEq V] (hG : G.IsBipartite) {u v : V}
    (huv : G.Adj u v) : G.IsCoreRetract {u, v} := by
  refine (IsClique.isCoreRetract_iff ?_).2 (by rwa [card_pair huv.ne])
  simpa [isClique_pair] using fun _ ↦ huv

/-- A single vertex is a core retract exactly when the graph has no edges. -/
@[simp]
theorem isCoreRetract_singleton_iff {v : V} : G.IsCoreRetract {v} ↔ G = ⊥ := by
  rw [IsClique.isCoreRetract_iff (by simp), card_singleton, colorable_one_iff]

/-- A core with a clique `s` that is colourable with `#s` colours has no vertex outside `s`, so
it is the complete graph on `s`. -/
theorem IsCore.coe_eq_univ_of_isClique (hG : G.IsCore) {s : Finset V}
    (hs : G.IsClique (s : Set V)) (h : G.Colorable #s) : (s : Set V) = Set.univ :=
  let ⟨r⟩ := ((IsClique.isCoreRetract_iff hs).2 h).nonempty_hom
  hG.eq_univ_of_hom_induce r

/-- A bipartite core with an edge `uv` has no vertex besides `u` and `v`. -/
theorem IsCore.eq_or_eq_of_colorable_two (hG : G.IsCore) (h : G.Colorable 2) {u v : V}
    (huv : G.Adj u v) (w : V) : w = u ∨ w = v := by
  classical
  obtain ⟨r⟩ := (IsBipartite.isCoreRetract_pair h huv).nonempty_hom
  have hw := hG.eq_univ_of_hom_induce r ▸ Set.mem_univ w
  simpa using hw

/-! ### Critical graphs are cores -/

/-- A graph that is not `n`-colourable, but is after deleting any one vertex, is a core. -/
theorem isCore_of_forall_colorable_induce_compl {n : ℕ} (hG : ¬G.Colorable n)
    (h : ∀ v, (G.induce {v}ᶜ).Colorable n) : G.IsCore := by
  -- Restrict the colouring of `G - v` along a homomorphism that misses `v`.
  have key {W : Type u} {H : SimpleGraph W} (f : H →g G) {v : V} (hv : ∀ x, f x ≠ v) :
      H.Colorable n :=
    (h v).of_hom ((induceHom f fun x _ ↦ hv x).comp H.induceUnivIso.symm.toHom)
  -- A finite subgraph that is not `n`-colourable contains every vertex.
  have : Finite V := by
    by_contra hV
    refine hG (nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' ↦ ?_)
    have hne : G'.verts ≠ Set.univ := fun h ↦ hV (Set.finite_univ_iff.1 (h ▸ hG'))
    have hv := ((Set.ne_univ_iff_exists_notMem _).1 hne).choose_spec
    exact (key G'.hom fun x ↦ ne_of_mem_of_not_mem x.property hv).some
  refine isCore_iff.2 fun f ↦ ?_
  refine Finite.surjective_iff_bijective.1 fun v ↦ ?_
  by_contra! hv
  exact hG (key f hv)

/-- A minimal imperfect graph is a core. -/
theorem IsMinimalImperfect.isCore (hG : G.IsMinimalImperfect) : G.IsCore :=
  isCore_of_forall_colorable_induce_compl hG.not_colorable_cliqueNum fun v ↦
    hG.colorable_induce_compl (Set.singleton_nonempty v)

/-! ### Cycles -/

/-- The cycle graph on `n` vertices is a core exactly when `n ≤ 2` or `n` is odd. -/
@[simp]
theorem isCore_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsCore ↔ n ≤ 2 ∨ Odd n := by
  rcases le_or_gt n 3 with h3 | h3
  · rw [cycleGraph_eq_top_iff.2 h3]
    simp only [isCore_top, true_iff]
    obtain h | rfl : n ≤ 2 ∨ n = 3 := by omega
    exacts [.inl h, .inr (by decide)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine .inr (Nat.not_even_iff_odd.1 fun hn ↦ ?_)
    -- An even cycle folds onto an edge, so a core on an even cycle has two vertices.
    have : NeZero n := ⟨by omega⟩
    obtain ⟨r⟩ := ((IsBipartite.cycleGraph_of_even hn).isCoreRetract_pair
      (TauCeti.cycleGraph_adj_add_one (by omega) 0)).nonempty_hom
    have hcard := congrArg Set.ncard (h.eq_univ_of_hom_induce r)
    rw [Set.ncard_coe_finset, Set.ncard_univ, Nat.card_fin] at hcard
    have := hcard ▸ card_le_two (a := (0 : Fin n)) (b := 0 + 1)
    omega
  · exact (isMinimalImperfect_cycleGraph_of_odd (by grind) (by grind)).isCore

/-- The cycle graph on an odd number of vertices is a core. -/
theorem isCore_cycleGraph_of_odd {n : ℕ} (hn : Odd n) : (cycleGraph n).IsCore :=
  isCore_cycleGraph_iff.2 (.inr hn)

/-- The cycle graph on an even number `n ≥ 4` of vertices is not a core: it folds onto an edge. -/
theorem not_isCore_cycleGraph_of_even {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    ¬(cycleGraph n).IsCore := fun h ↦ by
  rcases isCore_cycleGraph_iff.1 h with h | h
  · omega
  · exact Nat.not_even_iff_odd.2 h hn

/-- **Odd cycles are cores.** -/
theorem IsOddCycle.isCore (hG : G.IsOddCycle) : G.IsCore := by
  obtain ⟨n, -, hn, ⟨e⟩⟩ := isOddCycle_iff.1 hG
  exact e.isCore_iff.2 (isCore_cycleGraph_of_odd hn)

end SimpleGraph
