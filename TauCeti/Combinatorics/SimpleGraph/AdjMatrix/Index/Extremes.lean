/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DynkinIndex
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Hong
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Smith
import TauCeti.Combinatorics.SimpleGraph.Star

/-!
# Extremes of the index of connected graphs and trees

Let `G` be a connected graph on `n` vertices with largest adjacency eigenvalue (index) `θ₁`. Then
`2 cos (π / (n + 1)) ≤ θ₁ ≤ n - 1`, with equality on the left only for the path `Pₙ` and on the
right only for the complete graph `Kₙ`. If `G` is a tree, then `θ₁ ≤ √(n - 1)`, with equality
only for the star `K_{1,n-1}`.

## Main results

* `SimpleGraph.largestEigenvalue_le_card_sub_one`,
  `SimpleGraph.largestEigenvalue_eq_card_sub_one_iff`: every graph on `n ≥ 1` vertices, connected
  or not, has `θ₁ ≤ n - 1`, with equality only for `Kₙ`.
* `SimpleGraph.Connected.largestEigenvalue_bounds`: both bounds for connected graphs, with the
  equality cases.
* `SimpleGraph.IsTree.le_largestEigenvalue`, `SimpleGraph.IsTree.largestEigenvalue_le`: the two
  bounds for trees, with the equality cases.

## Implementation notes

The lower bound is usually proved by grafting pendant paths, which decreases the index of a tree
until it is a path. Here it is read off Smith's classification: a connected graph of index below
`2` is the diagram of a simply-laced Dynkin type of rank `n`
(`SimpleGraph.Connected.largestEigenvalue_lt_two_iff`), its index is `2 cos (π / h)` for the
Coxeter number `h`, and `h ≥ n + 1` with equality only in type `Aₙ`, whose diagram is the path. The
upper bound for trees is Hong's bound with `n - 1` edges.

## References

* Z. Stanić, *Inequalities for Graph Eigenvalues*, LMS Lecture Note Series 423, Cambridge
  University Press (2015), (2.1), p. 28, (2.59), p. 53, and Theorem 2.67, p. 71.
* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Theorem 8.1.17, p. 236.
-/

public section

open Real TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

variable (G) in
/-- The index of a graph on `n` vertices is at most `n - 1`. -/
theorem largestEigenvalue_le_card_sub_one : G.largestEigenvalue ≤ Fintype.card V - 1 :=
  (largestEigenvalue_mono le_top).trans_eq largestEigenvalue_top

/-- The complete graph is the only graph on `n` vertices with index `n - 1`. -/
theorem largestEigenvalue_eq_card_sub_one_iff :
    G.largestEigenvalue = Fintype.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hlt := (Copy.ofLE G ⊤ le_top).largestEigenvalue_le.2 connected_top
      (.inr (Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.2 (lt_top_iff_ne_top.2 hne))))
    rw [largestEigenvalue_top] at hlt
    exact hlt.ne h
  · subst h
    exact largestEigenvalue_top

/-- A connected graph on `n` vertices that is not a path has index greater than
`2 cos (π / (n + 1))`. -/
private theorem Connected.two_mul_cos_lt_largestEigenvalue (hG : G.Connected)
    (h : ¬Nonempty (G ≃g pathGraph (Fintype.card V))) :
    2 * cos (π / (Fintype.card V + 1)) < G.largestEigenvalue := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcos {x : ℝ} (hx : 0 ≤ x) (hlt : x < π / (Fintype.card V + 1)) :
      2 * cos (π / (Fintype.card V + 1)) < 2 * cos x :=
    mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi hx
      (div_le_self pi_pos.le (by linarith)) hlt) two_pos
  rcases le_or_gt 2 G.largestEigenvalue with h2 | h2
  · refine lt_of_lt_of_le ?_ h2
    simpa using hcos le_rfl (by positivity)
  -- `G` is a Dynkin diagram of rank `n`, not of type `A`, so its Coxeter number exceeds `n + 1`.
  obtain ⟨t, ht, hs, ⟨e⟩⟩ := hG.largestEigenvalue_lt_two_iff.1 h2
  have hcard : Fintype.card V = t.rank := by simpa using Fintype.card_congr e.toEquiv
  have : Nonempty (Fin t.rank) := ⟨e (Classical.arbitrary V)⟩
  rw [largestEigenvalue_eq_of_adjSpectrum_eq e.adjSpectrum_eq,
    DynkinType.largestEigenvalue_diagramGraph_cartanMatrix ht hs]
  refine hcos (by positivity) ?_
  have hne : t.coxeterNumber ≠ t.rank + 1 := by
    rw [ne_eq, DynkinType.coxeterNumber_eq_rank_add_one_iff ht]
    rintro ⟨n, rfl⟩
    refine h ⟨?_⟩
    rw [hcard, DynkinType.rank_A, ← DynkinType.diagramGraph_cartanMatrix_A,
      ← DynkinType.cartanMatrix_A]
    exact e
  have hlt : t.rank + 1 < t.coxeterNumber :=
    lt_of_le_of_ne (DynkinType.rank_lt_coxeterNumber ht) hne.symm
  rw [hcard]
  exact div_lt_div_of_pos_left pi_pos (by positivity) (by exact_mod_cast hlt)

/-- **Extremes of the index of connected graphs.** A connected graph on `n` vertices has index
`θ₁` with `2 cos (π / (n + 1)) ≤ θ₁ ≤ n - 1`, with equality on the left only for the path `Pₙ` and
on the right only for the complete graph `Kₙ`. -/
theorem Connected.largestEigenvalue_bounds (hG : G.Connected) :
    2 * cos (π / (Fintype.card V + 1)) ≤ G.largestEigenvalue ∧
      G.largestEigenvalue ≤ Fintype.card V - 1 ∧
      (G.largestEigenvalue = 2 * cos (π / (Fintype.card V + 1)) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) ∧
      (G.largestEigenvalue = Fintype.card V - 1 ↔ G = ⊤) := by
  have hpath (e : G ≃g pathGraph (Fintype.card V)) :
      G.largestEigenvalue = 2 * cos (π / (Fintype.card V + 1)) := by
    have : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
    rw [largestEigenvalue_eq_of_adjSpectrum_eq e.adjSpectrum_eq, largestEigenvalue_pathGraph]
  refine ⟨?_, G.largestEigenvalue_le_card_sub_one, ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ hpath e⟩,
    largestEigenvalue_eq_card_sub_one_iff⟩
  · by_cases h : Nonempty (G ≃g pathGraph (Fintype.card V))
    · exact (hpath h.some).ge
    · exact (hG.two_mul_cos_lt_largestEigenvalue h).le
  · by_contra hne
    exact (hG.two_mul_cos_lt_largestEigenvalue hne).ne' h

/-- **The index of a tree, lower bound.** A tree on `n` vertices has index at least
`2 cos (π / (n + 1))`, with equality only for the path `Pₙ`. -/
theorem IsTree.le_largestEigenvalue (hG : G.IsTree) :
    2 * cos (π / (Fintype.card V + 1)) ≤ G.largestEigenvalue ∧
      (G.largestEigenvalue = 2 * cos (π / (Fintype.card V + 1)) ↔
        Nonempty (G ≃g pathGraph (Fintype.card V))) :=
  ⟨hG.connected.largestEigenvalue_bounds.1, hG.connected.largestEigenvalue_bounds.2.2.1⟩

/-- **The index of a tree, upper bound.** A tree on `n` vertices has index at most `√(n - 1)`,
with equality only for the star `K_{1,n-1}`. -/
theorem IsTree.largestEigenvalue_le (hG : G.IsTree) :
    G.largestEigenvalue ≤ √(Fintype.card V - 1) ∧
      (G.largestEigenvalue = √(Fintype.card V - 1) ↔
        Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1)))) := by
  have hedges : (2 * G.edgeFinset.card - Fintype.card V + 1 : ℝ) = Fintype.card V - 1 := by
    rw [← hG.card_edgeFinset]
    push_cast
    ring
  obtain ⟨hle, hiff⟩ := hG.connected.largestEigenvalue_le_hong
  rw [hedges] at hle hiff
  refine ⟨hle, hiff.trans (or_iff_left_of_imp fun htop ↦ ?_)⟩
  -- A complete graph without triangles has at most two vertices, so it is a star.
  have hcard : Fintype.card V = Fintype.card (Fin (Fintype.card V - 1)) + 1 := by
    rw [Fintype.card_fin, Nat.sub_add_cancel Fintype.card_pos]
  rw [nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph hcard]
  have c := Classical.arbitrary V
  refine ⟨c, ?_⟩
  ext a b
  rw [starGraph_adj, htop, top_adj]
  refine ⟨fun hab ↦ ⟨hab, ?_⟩, And.left⟩
  by_contra! hc
  subst htop
  exact hG.isAcyclic.not_adj_of_adj_of_adj (b := c) (by simpa using hc.1) (by simpa using hc.2.symm)
    (by simpa using hab)

end SimpleGraph
