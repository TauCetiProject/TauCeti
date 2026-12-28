/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Chordal.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Combinatorics.SimpleGraph.Perfect.Comparability
import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement
import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Uniqueness

/-!
# Examples of perfect and imperfect graphs

This file computes chromatic, clique and independence numbers of the standard small examples of
the theory of perfect graphs, and decides which of them are perfect, chordal or comparability
graphs.

* *The pentagon* `cycleGraph 5` has `χ = 3` and `ω = α = 2`. It is not perfect, and it fails
  Lovász's condition `|V| ≤ α · ω` on its whole vertex set. It is isomorphic to its complement.
* *Graphs on few vertices*: every graph on at most four vertices is perfect, and a graph on five
  vertices is perfect unless it is a pentagon.
* *The disjoint union of a pentagon and a triangle* has `χ = ω = 3` but is not perfect: perfection
  asks for equality on every induced subgraph, not only on the whole graph.
* *The 4-cycle and the triangular prism* (the complement of `cycleGraph 6`) are perfect and not
  chordal, so the converse of the perfection of chordal graphs fails.
* *The complete bipartite graph `K_(2, 3)`* is a comparability graph and is not chordal, with
  `χ = ω = 2`. Its complement, a triangle beside an edge, has `χ = ω = 3`. Complements of bipartite
  graphs are perfect.
* *The heptagon* `cycleGraph 7` has `χ = 3` and `ω = 2`, and its complement has `χ = 4` and
  `ω = 3`; as the perfect graph theorem requires, both are imperfect.

## References

* R. Diestel, *Graph Theory*, sixth edition, Chapter 5, §5.5 and Exercises 41 and 43.
-/

public section

open SimpleGraph

namespace TauCeti.PerfectExample

/-! ### The pentagon -/

/-- The pentagon has chromatic number three and clique and independence number two. -/
example : (cycleGraph 5).chromaticNumber = 3 ∧ (cycleGraph 5).cliqueNum = 2 ∧
    (cycleGraph 5).indepNum = 2 :=
  ⟨chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide), by simp [cliqueNum_cycleGraph],
    indepNum_cycleGraph (by decide)⟩

/-- The pentagon is not perfect. -/
example : ¬(cycleGraph 5).IsPerfect :=
  not_isPerfect_cycleGraph_of_odd le_rfl (by decide)

/-- The pentagon fails Lovász's condition on its whole vertex set: `α · ω = 4 < 5`. -/
example : (cycleGraph 5).indepNum * (cycleGraph 5).cliqueNum < Nat.card (Fin 5) := by
  simp [indepNum_cycleGraph, cliqueNum_cycleGraph]

/-- The pentagon is isomorphic to its complement, which is therefore not perfect either. -/
example : Nonempty (cycleGraph 5 ≃g (cycleGraph 5)ᶜ) ∧ ¬(cycleGraph 5)ᶜ.IsPerfect :=
  ⟨nonempty_iso_compl_cycleGraph_five, not_isPerfect_compl_cycleGraph_of_odd le_rfl (by decide)⟩

/-! ### Graphs on few vertices -/

/-- Every graph on four vertices is perfect. -/
example (G : SimpleGraph (Fin 4)) : G.IsPerfect :=
  isPerfect_of_natCard_le_four (by simp)

/-- A graph on five vertices is perfect exactly when it is not a pentagon. -/
example (G : SimpleGraph (Fin 5)) : G.IsPerfect ↔ IsEmpty (G ≃g cycleGraph 5) := by
  rw [← not_nonempty_iff, ← not_isPerfect_iff_nonempty_iso_cycleGraph_five (by simp), not_not]

/-! ### A pentagon beside a triangle -/

/-- The disjoint union of a pentagon and a triangle. -/
abbrev pentagonTriangle : SimpleGraph (Fin 5 ⊕ Fin 3) :=
  cycleGraph 5 ⊕g ⊤

/-- The disjoint union of a pentagon and a triangle has chromatic number three. -/
theorem chromaticNumber_pentagonTriangle : pentagonTriangle.chromaticNumber = 3 := by
  simp [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide), chromaticNumber_top]

/-- The disjoint union of a pentagon and a triangle has clique number three: the triangle is a
clique, and no clique is larger than the chromatic number. -/
theorem cliqueNum_pentagonTriangle : pentagonTriangle.cliqueNum = 3 := by
  have ht : pentagonTriangle.IsClique ↑({.inr 0, .inr 1, .inr 2} : Finset (Fin 5 ⊕ Fin 3)) := by
    simp [isClique_insert]
  have hle := cliqueNum_le_chromaticNumber (G := pentagonTriangle)
  rw [chromaticNumber_pentagonTriangle] at hle
  exact le_antisymm (by exact_mod_cast hle) (by simpa using ht.card_le_cliqueNum)

/-- The disjoint union of a pentagon and a triangle has `χ = ω` and is not perfect: the
pentagon is an induced subgraph. -/
example : pentagonTriangle.chromaticNumber = pentagonTriangle.cliqueNum ∧
    ¬pentagonTriangle.IsPerfect := by
  refine ⟨by rw [chromaticNumber_pentagonTriangle, cliqueNum_pentagonTriangle, Nat.cast_ofNat],
    fun h ↦ not_isPerfect_cycleGraph_of_odd le_rfl (by decide) ?_⟩
  exact h.of_isIndContained Embedding.sumInl.isIndContained

/-! ### Perfect graphs that are not chordal -/

/-- The 4-cycle is perfect and not chordal. -/
example : (cycleGraph 4).IsPerfect ∧ ¬(cycleGraph 4).IsChordal :=
  ⟨isPerfect_cycleGraph_iff.2 (.inl (by decide)), not_isChordal_cycleGraph le_rfl⟩

/-- The triangular prism, the complement of the hexagon. -/
abbrev prism : SimpleGraph (Fin 6) :=
  (cycleGraph 6)ᶜ

/-- The vertices `0, 2, 5, 3` of the prism span an induced 4-cycle. -/
def prismSquare : cycleGraph 4 ↪g prism where
  toFun := ![0, 2, 5, 3]
  inj' := by decide
  map_rel_iff' := by decide

/-- The triangular prism is perfect, as the complement of a bipartite graph. -/
theorem isPerfect_prism : prism.IsPerfect :=
  isPerfect_compl_iff.2 (isPerfect_cycleGraph_iff.2 (.inl (by decide)))

/-- The triangular prism is not chordal. -/
example : ¬prism.IsChordal :=
  fun h ↦ h.not_isIndContained le_rfl prismSquare.isIndContained

/-- The triangular prism has chromatic number and clique number three. -/
example : prism.chromaticNumber = 3 ∧ prism.cliqueNum = 3 := by
  have hω : prism.cliqueNum = 3 := by rw [cliqueNum_compl, indepNum_cycleGraph (by decide)]
  refine ⟨?_, hω⟩
  simp [isPerfect_prism.chromaticNumber_eq_cliqueNum, hω]

/-! ### The complete bipartite graph `K_(2, 3)` -/

/-- The complete bipartite graph `K_(2, 3)`. -/
abbrev k23 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 2) (Fin 3)

/-- The vertices `inl 0, inr 0, inl 1, inr 1` of `K_(2, 3)` span an induced 4-cycle. -/
def k23Square : cycleGraph 4 ↪g k23 where
  toFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  inj' := by decide
  map_rel_iff' := by decide

/-- `K_(2, 3)` is a comparability graph and is not chordal. -/
example : k23.IsComparabilityGraph ∧ ¬k23.IsChordal :=
  ⟨(IsBipartite.completeBipartiteGraph _ _).isComparabilityGraph,
    fun h ↦ h.not_isIndContained le_rfl k23Square.isIndContained⟩

/-- `K_(2, 3)` has chromatic number and clique number two. -/
example : k23.chromaticNumber = 2 ∧ k23.cliqueNum = 2 := by
  have hadj : k23.Adj (.inl 0) (.inr 0) := by simp
  have hle := cliqueNum_le_chromaticNumber (G := k23)
  have hχ := (IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)).chromaticNumber_le
  have hω : k23.cliqueNum = 2 :=
    le_antisymm (by exact_mod_cast hle.trans hχ) (Adj.two_le_cliqueNum hadj)
  exact ⟨le_antisymm hχ (by simpa [hω] using hle), hω⟩

/-- The complement of `K_(2, 3)` is a triangle beside an edge. -/
theorem compl_k23 : k23ᶜ = (⊤ : SimpleGraph (Fin 2)) ⊕g ⊤ := by
  ext (a | a) (b | b) <;> simp

/-- The complement of `K_(2, 3)` has chromatic number and clique number three. -/
example : k23ᶜ.chromaticNumber = 3 ∧ k23ᶜ.cliqueNum = 3 := by
  refine ⟨?_, by simp [k23]⟩
  rw [compl_k23, chromaticNumber_sum, chromaticNumber_top, chromaticNumber_top]
  norm_num

/-- The complement of a bipartite graph is perfect. -/
example {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) : Gᶜ.IsPerfect :=
  hG.isComparabilityGraph.isPerfect_compl

/-! ### The heptagon -/

/-- The heptagon has chromatic number three and clique number two. -/
example : (cycleGraph 7).chromaticNumber = 3 ∧ (cycleGraph 7).cliqueNum = 2 :=
  ⟨chromaticNumber_cycleGraph_of_odd 7 (by decide) (by decide), by simp [cliqueNum_cycleGraph]⟩

/-- The complement of the heptagon has clique number three. -/
example : (cycleGraph 7)ᶜ.cliqueNum = 3 := by
  rw [cliqueNum_compl, indepNum_cycleGraph (by decide)]

/-- The complement of the heptagon has chromatic number four: the heptagon is covered by the four
cliques `{0, 1}`, `{2, 3}`, `{4, 5}` and `{6}`, and by no three cliques, which have at most two
vertices each. -/
theorem chromaticNumber_compl_heptagon : (cycleGraph 7)ᶜ.chromaticNumber = 4 := by
  have hc : (cycleGraph 7)ᶜ.Colorable 4 := ⟨Coloring.mk (fun i ↦ ⟨i / 2, by omega⟩) (by decide)⟩
  refine le_antisymm hc.chromaticNumber_le (le_chromaticNumber_iff_colorable.2 fun m hm ↦ ?_)
  have := hm.card_le_mul_indepNum
  rw [Fintype.card_fin, indepNum_compl, cliqueNum_cycleGraph] at this
  norm_num at this
  exact_mod_cast (by omega : 4 ≤ m)

/-- The heptagon and its complement are both imperfect. -/
example : ¬(cycleGraph 7).IsPerfect ∧ ¬(cycleGraph 7)ᶜ.IsPerfect :=
  ⟨not_isPerfect_cycleGraph_of_odd (by decide) (by decide),
    not_isPerfect_compl_cycleGraph_of_odd (by decide) (by decide)⟩

end TauCeti.PerfectExample
