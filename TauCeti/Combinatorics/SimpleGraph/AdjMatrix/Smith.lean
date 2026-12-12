/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PosDef
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Recognition
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Deletion

/-!
# Smith's theorem: connected graphs with index at most two

Smith's theorem classifies the connected finite simple graphs whose index (largest adjacency
eigenvalue) `θ₁` is at most `2`:

* `θ₁ < 2` exactly when the graph is a simply-laced Dynkin diagram `A_n`, `D_n`, `E₆`, `E₇`
  or `E₈`;
* `θ₁ = 2` exactly when the graph is the graph of a valid affine simply-laced diagram other than
  affine `A₁`: a cycle of affine type `A_n` with `n ≥ 2`, a tree of affine type `D_n` with
  `n ≥ 4`, or one of the affine types `E₆`, `E₇`, `E₈`. The diagram is then unique.

The graphs of these affine diagrams are Smith's graphs. Every connected graph with `θ₁ ≤ 2` is
an induced subgraph of one of them, and every connected graph with `θ₁ > 2` properly contains one
of them, as a subgraph that need not be induced.

Equivalently, for a connected graph, `θ₁ = 2` exactly when there is a nonzero natural weight `a`
on the vertices with `∑_{j ∼ i} a j = 2 a i` at every vertex.

The spectral side enters only through the form `2I - A` (`SimpleGraph.graphCartanMatrix`): the
index is below `2` exactly when `2I - A` is positive definite, and equal to `2` exactly when it is
positive semidefinite and singular (`Combinatorics/SimpleGraph/AdjMatrix/PosDef.lean`). The
classification of the graphs with these forms is already known: positive definite forms are the
Dynkin diagrams (`SimpleGraph.posDef_graphCartanMatrix_iff`, stated over `ℚ`, which agrees with
`ℝ` by `SimpleGraph.posDef_graphCartanMatrix_iff_posDef_rat`), and singular positive semidefinite
forms on connected graphs are the affine diagrams
(`SimpleGraph.Connected.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso`).

## Main results

* `SimpleGraph.Connected.largestEigenvalue_lt_two_iff`: **Smith, part one**.
* `SimpleGraph.isAcyclic_of_largestEigenvalue_lt_two`: a graph with index below `2`, connected or
  not, is a forest.
* `SimpleGraph.Connected.largestEigenvalue_eq_two_iff_exists_nat`: a connected graph has index `2`
  exactly when `2I - A` has a nonzero natural null vector.
* `SimpleGraph.Connected.largestEigenvalue_eq_two_iff`: **Smith, part two**.
* `SimpleGraph.Connected.exists_embedding_of_largestEigenvalue_le_two`: a connected graph with
  `θ₁ ≤ 2` is an induced subgraph of the graph of a valid affine diagram other than affine `A₁`.
* `SimpleGraph.Connected.exists_isContained_of_two_lt_largestEigenvalue`: a connected graph with
  `θ₁ > 2` contains the graph of such a diagram with fewer vertices or fewer edges.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Theorem 3.1.3, pp. 34–35.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Theorem 3.11.1, p. 92.
* J. H. Smith, *Some properties of the spectrum of a graph*, in *Combinatorial Structures and
  their Applications*, Gordon and Breach (1970), 403–406.
-/

public section

namespace SimpleGraph

open Finset TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [Nonempty V]

/-- **Smith's theorem, part one.** A connected finite simple graph has index `θ₁ < 2` exactly
when it is isomorphic to the diagram of a valid simply-laced Dynkin type, that is, to one of
`A_n`, `D_n`, `E₆`, `E₇` and `E₈`. -/
theorem Connected.largestEigenvalue_lt_two_iff (hG : G.Connected) :
    G.largestEigenvalue < 2 ↔ ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (G ≃g diagramGraph t.cartanMatrix) := by
  rw [largestEigenvalue_lt_two_iff_posDef, posDef_graphCartanMatrix_iff_posDef_rat,
    posDef_graphCartanMatrix_iff hG]

/-- **A graph with index `θ₁ < 2` is a forest**, whether or not it is connected. -/
theorem isAcyclic_of_largestEigenvalue_lt_two (h : G.largestEigenvalue < 2) : G.IsAcyclic := by
  have := (isFiniteType_graphCartanMatrix_of_posDef
    (G.largestEigenvalue_lt_two_iff_posDef.mp h)).isAcyclic_diagramGraph
  rwa [diagramGraph_graphCartanMatrix] at this

/-- **A connected graph has index `2` exactly when `2I - A` has a nonzero natural null vector**:
a nonzero weight `a : V → ℕ` with `∑_{j ∼ i} a j = 2 * a i` at every vertex. Such a weight is
then positive (`SimpleGraph.Preconnected.pos_of_sum_eq_two_mul`). -/
theorem Connected.largestEigenvalue_eq_two_iff_exists_nat (hG : G.Connected) :
    G.largestEigenvalue = 2 ↔
      ∃ a : V → ℕ, a ≠ 0 ∧ ∀ i, ∑ j ∈ G.neighborFinset i, a j = 2 * a i := by
  rw [largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero,
    hG.preconnected.exists_sum_eq_two_mul_iff_posSemidef_and_det_eq_zero ℝ]

/-- **Smith's theorem, part two.** A connected finite simple graph has index `θ₁ = 2` exactly when
it is isomorphic to the graph of a valid graphical affine type, which is then unique: a cycle of
affine type `A_n` with `n ≥ 2`, a tree of affine type `D_n` with `n ≥ 4`, or one of the affine
types `E₆`, `E₇` and `E₈`. -/
theorem Connected.largestEigenvalue_eq_two_iff (hG : G.Connected) :
    G.largestEigenvalue = 2 ↔
      ∃! t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (G ≃g t.graph) := by
  rw [largestEigenvalue_eq_two_iff_posSemidef_and_det_eq_zero,
    hG.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso ℝ]

/-! ### Subgraphs and supergraphs of Smith's graphs -/

/-- **Every connected graph with index `θ₁ ≤ 2` is an induced subgraph of a Smith graph**: it
embeds into the graph of a valid graphical affine type, that is, into a cycle of affine type `A_n`
with `n ≥ 2`, a tree of affine type `D_n` with `n ≥ 4`, or the graph of affine `E₆`, `E₇` or
`E₈`. -/
theorem Connected.exists_embedding_of_largestEigenvalue_le_two (hG : G.Connected)
    (h : G.largestEigenvalue ≤ 2) :
    ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (G ↪g t.graph) := by
  obtain hlt | heq := h.lt_or_eq
  · obtain ⟨s, hs, -, ⟨e⟩⟩ := hG.largestEigenvalue_lt_two_iff.mp hlt
    obtain ⟨t, ht, hg, ⟨f⟩⟩ := DynkinType.exists_affineDynkinType_embedding hs
    exact ⟨t, ht, hg, ⟨e.toEmbedding.trans f⟩⟩
  · obtain ⟨t, ⟨ht, hg, ⟨e⟩⟩, -⟩ := hG.largestEigenvalue_eq_two_iff.mp heq
    exact ⟨t, ht, hg, ⟨e.toEmbedding⟩⟩

/-- **Every connected graph with index `θ₁ > 2` properly contains a Smith graph**: it contains a
copy, not necessarily induced, of the graph of a valid graphical affine type, and that graph has
fewer vertices or fewer edges than `G`. -/
theorem Connected.exists_isContained_of_two_lt_largestEigenvalue (hG : G.Connected)
    (h : 2 < G.largestEigenvalue) :
    ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ t.graph ⊑ G ∧
      (t.nodes < Fintype.card V ∨ #t.graph.edgeFinset < #G.edgeFinset) := by
  -- By Smith's theorem, part one, `G` is not a Dynkin diagram, so it contains an affine diagram.
  have hD : ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (G ≃g diagramGraph t.cartanMatrix) :=
    fun hD ↦ h.not_gt (hG.largestEigenvalue_lt_two_iff.mpr
      ((exists_valid_isSimplyLaced_dynkinType_iso_iff G).mpr hD))
  obtain ⟨t, ht, hg, ⟨f⟩⟩ :=
    hG.exists_isContained_affineDynkinType_of_not_exists_dynkinType_iso hD
  refine ⟨t, ht, hg, ⟨f⟩, ?_⟩
  -- A copy missing no vertex and no edge is an isomorphism, which part two excludes.
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  obtain ⟨e, -⟩ := f.exists_iso_of_card_le (by simpa using hcon.1) hcon.2
  exact h.ne' (hG.largestEigenvalue_eq_two_iff.mpr
    ⟨t, ⟨ht, hg, ⟨e.symm⟩⟩, fun t' ⟨ht', _, ⟨e'⟩⟩ ↦
      AffineDynkinType.eq_of_graph_iso ht' ht (e'.symm.trans e.symm)⟩)

end SimpleGraph
