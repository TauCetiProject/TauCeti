/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Clique.CliqueCoclique
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Perfect graphs

The chromatic number of a graph is at least its clique number
(`SimpleGraph.cliqueNum_le_chromaticNumber`). A graph is *perfect* (`SimpleGraph.IsPerfect`) when
equality holds for every subgraph induced on a finite set of vertices. On a finite vertex type these
are all the induced subgraphs, and this is the usual definition; since only finite induced subgraphs
are involved, the definition makes sense for every graph. The closure results (induced containment,
induced subgraphs, isomorphism) and the complete, edgeless, bipartite and cycle graph results need
no finiteness assumption, while the characterisation through all induced subgraphs, the whole-graph
equality of chromatic number and clique number, and the colouring with as many colours as the clique
number need a finite vertex type.

Perfection passes to graphs induced-contained in a perfect graph, in particular to induced
subgraphs and to isomorphic graphs. A finite perfect graph can be coloured with as many colours
as its clique number. Complete graphs and bipartite graphs are perfect. An odd cycle on at least
five vertices has chromatic number three and no triangle. A cycle graph is perfect exactly when
it is even or has at most three vertices. The complement of an odd cycle graph on at least five
vertices is also imperfect.

## Main definitions

* `SimpleGraph.IsPerfect G`: every subgraph of `G` induced on a finite set of vertices has
  chromatic number equal to its clique number.

## Main results

* `SimpleGraph.isPerfect_iff_forall_colorable`: `G` is perfect exactly when every subgraph induced
  on a finite set of vertices can be coloured with as many colours as its clique number.
* `SimpleGraph.isPerfect_iff_of_finite`: on a finite vertex type, `G` is perfect exactly when
  every induced subgraph has chromatic number equal to its clique number.
* `SimpleGraph.IsPerfect.chromaticNumber_eq_cliqueNum`: a finite perfect graph has chromatic
  number equal to its clique number.
* `SimpleGraph.IsPerfect.of_isIndContained`, `SimpleGraph.IsPerfect.induce`,
  `SimpleGraph.Iso.isPerfect_iff`: perfection passes to induced subgraphs and is invariant under
  isomorphism.
* `SimpleGraph.isPerfect_top`, `SimpleGraph.IsBipartite.isPerfect`: complete graphs and bipartite
  graphs are perfect.
* `SimpleGraph.isPerfect_cycleGraph_iff`: `cycleGraph n` is perfect exactly when `n` is even or
  `n ≤ 3`.
* `SimpleGraph.not_isPerfect_compl_cycleGraph_of_odd`: an odd antihole is imperfect.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Section 5.5.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *Progress on perfect graphs*,
  Mathematical Programming 97 (2003), 405–422, §1, for odd antihole imperfection.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is *perfect* when every subgraph induced on a finite set of vertices has chromatic
number equal to its clique number. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, (G.induce (s : Set V)).chromaticNumber = (G.induce (s : Set V)).cliqueNum

theorem isPerfect_def :
    G.IsPerfect ↔
      ∀ s : Finset V, (G.induce (s : Set V)).chromaticNumber = (G.induce (s : Set V)).cliqueNum :=
  Iff.rfl

/-- In a perfect graph, the subgraph induced on a finite set of vertices has chromatic number equal
to its clique number. -/
theorem IsPerfect.chromaticNumber_induce_eq (hG : G.IsPerfect) {s : Set V} (hs : s.Finite) :
    (G.induce s).chromaticNumber = (G.induce s).cliqueNum := by
  have := hG hs.toFinset
  rwa [hs.coe_toFinset] at this

/-- A graph is perfect exactly when every subgraph induced on a finite set of vertices has
chromatic number equal to its clique number. -/
theorem isPerfect_iff_forall_finite :
    G.IsPerfect ↔
      ∀ s : Set V, s.Finite → (G.induce s).chromaticNumber = (G.induce s).cliqueNum :=
  ⟨fun hG _ hs ↦ hG.chromaticNumber_induce_eq hs, fun h s ↦ h s s.finite_toSet⟩

/-- On a finite vertex type, a graph is perfect exactly when every induced subgraph has chromatic
number equal to its clique number. -/
theorem isPerfect_iff_of_finite [Finite V] :
    G.IsPerfect ↔ ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum :=
  ⟨fun hG s ↦ hG.chromaticNumber_induce_eq s.toFinite, fun h s ↦ h s⟩

/-- A graph is perfect exactly when every subgraph induced on a finite set of vertices can be
coloured with as many colours as its clique number. -/
theorem isPerfect_iff_forall_colorable :
    G.IsPerfect ↔
      ∀ s : Finset V, (G.induce (s : Set V)).Colorable (G.induce (s : Set V)).cliqueNum :=
  forall_congr' fun _ ↦ ⟨fun h ↦ chromaticNumber_le_iff_colorable.1 h.le,
    fun h ↦ h.chromaticNumber_le.antisymm cliqueNum_le_chromaticNumber⟩

/-- A finite perfect graph has chromatic number equal to its clique number. -/
theorem IsPerfect.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsPerfect) :
    G.chromaticNumber = G.cliqueNum := by
  rw [← chromaticNumber_congr G.induceUnivIso, ← cliqueNum_congr G.induceUnivIso]
  exact hG.chromaticNumber_induce_eq Set.finite_univ

/-- A finite perfect graph can be coloured with as many colours as its clique number. -/
theorem IsPerfect.colorable_cliqueNum [Finite V] (hG : G.IsPerfect) : G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.1 hG.chromaticNumber_eq_cliqueNum.le

/-- A graph contained as an induced subgraph in a perfect graph is perfect. -/
theorem IsPerfect.of_isIndContained (hG : G.IsPerfect) (h : H ⊴ G) : H.IsPerfect := by
  obtain ⟨f⟩ := h
  intro t
  -- the subgraph of `H` induced on `t` is isomorphic to the subgraph of `G` induced on its image
  let e := (f.comp (Embedding.induce (t : Set W))).isoInduceRange
  rw [chromaticNumber_congr e, cliqueNum_congr e]
  exact hG.chromaticNumber_induce_eq (Set.finite_range _)

/-- Every induced subgraph of a perfect graph is perfect. -/
theorem IsPerfect.induce (hG : G.IsPerfect) (s : Set V) : (G.induce s).IsPerfect :=
  hG.of_isIndContained (Embedding.induce s).isIndContained

/-- Perfection is invariant under graph isomorphism. -/
theorem Iso.isPerfect_iff (e : G ≃g H) : G.IsPerfect ↔ H.IsPerfect :=
  ⟨fun h ↦ h.of_isIndContained e.isIndContained', fun h ↦ h.of_isIndContained e.isIndContained⟩

/-- Complete graphs are perfect. -/
@[simp]
theorem isPerfect_top : (⊤ : SimpleGraph V).IsPerfect := fun s ↦ by
  rw [induce_top, chromaticNumber_top, cliqueNum_top, Nat.card_eq_fintype_card]

/-- Bipartite graphs are perfect. -/
theorem IsBipartite.isPerfect (hG : G.IsBipartite) : G.IsPerfect := by
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  by_cases hbot : G.induce (s : Set V) = ⊥
  · -- an induced subgraph without edges needs one colour, or none if it is empty
    rw [hbot]
    cases isEmpty_or_nonempty (s : Set V)
    · exact .of_isEmpty _
    · rw [cliqueNum_bot]
      exact colorable_one_iff.2 rfl
  · -- otherwise an edge is a clique on two vertices, and two colours suffice
    classical
    obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hbot
    have hc : (G.induce (s : Set V)).IsClique (({u, v} : Finset _) : Set _) := by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ huv
    have := hc.card_le_cliqueNum
    rw [Finset.card_pair huv.ne] at this
    exact (hG.of_hom (Embedding.induce _).toHom).mono this

/-- Graphs without edges are perfect. -/
@[simp]
theorem isPerfect_bot : (⊥ : SimpleGraph V).IsPerfect :=
  IsBipartite.isPerfect ((colorable_one_iff.2 rfl).mono one_le_two)

/-- An odd cycle graph on at least five vertices is not perfect: it has chromatic number three
and no triangle. -/
theorem not_isPerfect_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬(cycleGraph n).IsPerfect := fun h ↦ by
  have hχ := chromaticNumber_cycleGraph_of_odd n (by omega) hodd
  rw [h.chromaticNumber_eq_cliqueNum, cliqueNum_cycleGraph, ite_eq_right (by omega)] at hχ
  norm_cast at hχ

/-- The complement of an odd cycle graph on at least five vertices is imperfect. -/
theorem not_isPerfect_compl_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬(cycleGraph n)ᶜ.IsPerfect := by
  intro h
  -- Rotations allow the clique–coclique bound on the cycle graph.
  have : NeZero n := ⟨by omega⟩
  have htrans : (cycleGraph n).IsVertexTransitive :=
    isVertexTransitive_iff.2 fun u v ↦
      ⟨TauCeti.cycleGraphAddRightIso (v - u), by
        rw [TauCeti.cycleGraphAddRightIso_apply, add_comm u, sub_add_cancel]⟩
  have hle := indepNum_mul_cliqueNum_le_of_isPretransitive
    (isVertexTransitive_iff_isPretransitive.1 htrans)
  rw [Fintype.card_fin] at hle
  -- Perfection of the complement forces the reverse bound by counting its colour classes.
  have hge := h.colorable_cliqueNum.card_le_mul_indepNum
  rw [Fintype.card_fin, cliqueNum_compl, indepNum_compl] at hge
  have hcard := le_antisymm hge hle
  rw [cliqueNum_cycleGraph, ite_eq_right (by omega)] at hcard
  obtain ⟨k, hk⟩ := hodd
  omega

/-- A cycle graph is perfect exactly when it has an even number of vertices or at most three
vertices. -/
theorem isPerfect_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsPerfect ↔ Even n ∨ n ≤ 3 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hc
    obtain ⟨hodd, hn⟩ := hc
    refine not_isPerfect_cycleGraph_of_odd ?_ hodd h
    obtain ⟨k, rfl⟩ := hodd
    omega
  · rintro (h | h)
    · exact (IsBipartite.cycleGraph_of_even h).isPerfect
    · rw [cycleGraph_eq_top_iff.2 h]
      exact isPerfect_top

end SimpleGraph
