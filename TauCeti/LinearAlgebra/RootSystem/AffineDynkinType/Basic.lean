/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdditiveFunction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Data.ZMod.Basic

/-!
# Affine simply-laced Dynkin diagrams

The simply-laced affine diagrams carry one node more than the corresponding finite simply-laced
diagram. Throughout this file a name such as `Aₙ` or `E₆` refers to the *affine* diagram, matching
the constructors below.

This file introduces the diagrams as an enumeration `TauCeti.AffineDynkinType`, attaches to each
its node count, its underlying `SimpleGraph` on `Fin t.nodes`, and its generalized Cartan matrix,
and proves the two facts every consumer needs about a *valid* diagram, one whose parameter is in
the range of the classification: it is connected, and its vector of *marks* is a null vector of the
Cartan matrix, positive at every node and normalized to `1` at a distinguished one. The marks span
the radical of the symmetrized form; only the null-vector half of that statement is proved here.

`TauCeti.DynkinType` has no affine constructors, and Mathlib's `CartanMatrix` family names no
affine type either, with one exception: the generalized `CartanMatrix.E n` continues the `E`
diagram past the finite range, and `CartanMatrix.E 9` is the affine `E₈` matrix under a different
numbering, and it is what the affine `E₈` matrix below is defined to be
(`TauCeti.AffineDynkinType.cartanMatrix_E8_eq_submatrix_cartanMatrix_E`). Tau Ceti also
already carries affine matrices as *obstructions* inside the finite-type classification:
`TauCeti.doubleForkCartanMatrix n` is the affine `Dₘ` matrix for `m = n + 5`, and
`TauCeti.starCartanMatrix` at `![2, 2, 2]`, `![1, 3, 3]` and `![1, 2, 5]` is the affine `E₆`, `E₇`
and `E₈` matrix. Those live on the sum and sigma index types that make the classification argument
uniform rather than on `Fin`, and their marks are rational and unnormalized --
`TauCeti.starMark ![2, 2, 2]` is `9` times the marks below -- so identifying them with the diagrams
of this file is a relabelling problem of its own, which this file does not address. For the three
stars it is done in `TauCeti/LinearAlgebra/RootSystem/AffineDynkinType/Star.lean`
(`TauCeti.AffineDynkinType.starCartanMatrix_two_two_two_eq_submatrix_E6` and its `E₇` and `E₈`
analogues); the affine `Dₘ` matrix `TauCeti.doubleForkCartanMatrix` is not identified here.
Relabelling the finite diagram left after deleting the affine node into the Bourbaki numbering is
`TauCeti.AffineDynkinType.bourbakiNode`, in
`TauCeti/LinearAlgebra/RootSystem/AffineDynkinType/Deletion.lean`. This file is the affine
complement, and it is deliberately *graph* first, because its consumers --
zigzag and preprojective algebras, and the McKay correspondence -- start from the diagram rather
than from a root system.

## Conventions

Except for `A₁`, an affine simply-laced diagram is a simple graph, and its generalized Cartan
matrix is `2I - A` for the adjacency matrix `A`. The exception is genuine: `A₁` has the
multiplicity-two matrix `!![2, -2; -2, 2]`, which is not `2I - A` for any simple graph
(`TauCeti.AffineDynkinType.cartanMatrix_A_one_ne_two_smul_one_sub_adjMatrix`). It is carved out by
`TauCeti.AffineDynkinType.IsGraphical`, the predicate `t ≠ A 1`, which every statement reading an
entry of the Cartan matrix off the graph assumes; the underlying graph of `A₁` is still defined,
as the single edge obtained by forgetting the multiplicity, but it does not determine the matrix.
The statements that survive at `A₁` -- the diagonal, the symmetry, the diagram of the matrix and
the null vector -- carry no such hypothesis.

The node numberings are chosen so that every node other than `0` has a neighbour with a smaller
number, which reduces connectedness to a single induction. Explicitly:

* `Aₙ` is the cycle on `Fin (n + 1)`, Mathlib's `SimpleGraph.cycleGraph`;
* `Dₙ` is the path `0 - 1 - ⋯ - (n-2)` with a further leaf `n - 1` attached at node `1` and a
  further leaf `n` attached at node `n - 3`. For `n = 4` those two attachment nodes coincide and
  the diagram is the four-leaf star, as it should be;
* `E₆`, `E₇`, `E₈` are the trees `T₃,₃,₃`, `T₂,₄,₄`, `T₂,₃,₆` with the trivalent node numbered `0`
  and the arms numbered consecutively outwards.

## Main definitions

* `TauCeti.AffineDynkinType`: the enumeration `Aₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`.
* `TauCeti.AffineDynkinType.nodes`, `.Valid`: node count, and the range on which the names of the
  classification are pairwise distinct.
* `TauCeti.AffineDynkinType.IsGraphical`: the diagrams other than `A₁`, those whose generalized
  Cartan matrix is read off a simple graph.
* `TauCeti.AffineDynkinType.graph`: the underlying simple graph.
* `TauCeti.AffineDynkinType.cartanMatrix`: the generalized Cartan matrix.
* `TauCeti.AffineDynkinType.marks`: the marks, and `.affineNode`, the node whose mark is `1`.

## Main results

* `TauCeti.AffineDynkinType.graph_connected`: every valid affine simply-laced diagram is
  connected.
* `TauCeti.AffineDynkinType.exists_adj_graph`: every node of a valid diagram has a neighbour.
* `TauCeti.AffineDynkinType.nontrivial_of_graph_isContained`: any graph containing a copy of a
  valid diagram has at least two vertices.
* `TauCeti.AffineDynkinType.isBipartite_graph_E6`, `.isBipartite_graph_E7`,
  `.isBipartite_graph_E8`: the exceptional diagrams are bipartite.
* `TauCeti.AffineDynkinType.eq_of_graph_iso`: valid affine diagrams with isomorphic graphs are
  equal.
* `TauCeti.AffineDynkinType.graph_A_adj`, `.graph_D_adj`, `.graph_E6_adj`, `.graph_E7_adj`,
  `.graph_E8_adj`: adjacency in each diagram, as a condition on node numbers.
* `TauCeti.AffineDynkinType.cartanMatrix_eq_graphCartanMatrix`: outside `A₁` the Cartan matrix is
  the matrix `2I - A` of the underlying graph, `SimpleGraph.graphCartanMatrix`.
* `TauCeti.AffineDynkinType.graph_eq_diagramGraph_cartanMatrix`: the graph is the diagram of the
  Cartan matrix in the sense of `TauCeti.diagramGraph`, at `A₁` too.
* `TauCeti.AffineDynkinType.cartanMatrix_E8_eq_submatrix_cartanMatrix_E`: affine `E₈` is Mathlib's
  `CartanMatrix.E 9`, relabelled, which is how it is defined.
* `TauCeti.AffineDynkinType.sum_marks_neighborFinset_eq_two_mul`: twice the mark of a node is the
  sum of the marks of its neighbours.
* `TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero`: the marks are a null vector,
  `Cδ = 0`.
* `TauCeti.AffineDynkinType.marks_affineNode`: the mark at the affine node is `1`.
* `SimpleGraph.exists_isContained_affineDynkinType_A_of_not_isAcyclic`: a graph with a cycle
  contains a copy of the cycle `Aₙ` for some `n ≥ 2`.

## References

See V. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Chapter 4 and Table Aff 1, for the
diagrams, their marks and the null root.
-/

public section

namespace TauCeti

open _root_.Matrix _root_.SimpleGraph

/-- The simply-laced affine Dynkin diagrams: the families `Aₙ` and `Dₙ`, whose constructors accept
every natural number, together with the three exceptional diagrams. The ranges on which these are
the affine simply-laced diagrams of the classification are carried by
`TauCeti.AffineDynkinType.Valid`, not by the constructors. -/
inductive AffineDynkinType where
  /-- The affine diagram `Aₙ`: the cycle on `n + 1` nodes for `n ≥ 2`, and for `n = 1` the two
  nodes joined by a double edge. -/
  | A (n : ℕ)
  /-- The affine diagram `Dₙ`, a path with two leaves attached at each end. -/
  | D (n : ℕ)
  /-- The exceptional affine diagram `E₆`. -/
  | E6
  /-- The exceptional affine diagram `E₇`. -/
  | E7
  /-- The exceptional affine diagram `E₈`. -/
  | E8
  deriving DecidableEq

namespace AffineDynkinType

/-- The number of nodes of an affine simply-laced diagram, one more than the rank of the finite
type it extends. This is exposed because it appears in the *type* of
`TauCeti.AffineDynkinType.graph`, so even reading `E6.graph` as a graph on `Fin 7` needs
`Fin E6.nodes` to reduce. -/
@[expose] def nodes : AffineDynkinType → ℕ
  | .A n => n + 1
  | .D n => n + 1
  | .E6 => 7
  | .E7 => 8
  | .E8 => 9

@[simp] lemma nodes_A (n : ℕ) : (A n).nodes = n + 1 := rfl
@[simp] lemma nodes_D (n : ℕ) : (D n).nodes = n + 1 := rfl
@[simp] lemma nodes_E6 : E6.nodes = 7 := rfl
@[simp] lemma nodes_E7 : E7.nodes = 8 := rfl
@[simp] lemma nodes_E8 : E8.nodes = 9 := rfl

lemma nodes_pos (t : AffineDynkinType) : 0 < t.nodes := by cases t <;> simp

instance (t : AffineDynkinType) : NeZero t.nodes := ⟨(t.nodes_pos).ne'⟩

/-- The ranges on which the affine simply-laced diagrams are pairwise distinct. Outside them the
names are degenerate or repeat one another: `A₀` names no diagram, while `D₃` is `A₃` and `D₂`
is `A₁ × A₁`. -/
def Valid : AffineDynkinType → Prop
  | .A n => 1 ≤ n
  | .D n => 4 ≤ n
  | .E6 | .E7 | .E8 => True

instance : DecidablePred Valid := fun t ↦
  match t with
  | .A n => inferInstanceAs (Decidable (1 ≤ n))
  | .D n => inferInstanceAs (Decidable (4 ≤ n))
  | .E6 | .E7 | .E8 => inferInstanceAs (Decidable True)

@[simp] lemma valid_A {n : ℕ} : (A n).Valid ↔ 1 ≤ n := Iff.rfl
@[simp] lemma valid_D {n : ℕ} : (D n).Valid ↔ 4 ≤ n := Iff.rfl
@[simp] lemma valid_E6 : E6.Valid := trivial
@[simp] lemma valid_E7 : E7.Valid := trivial
@[simp] lemma valid_E8 : E8.Valid := trivial

/-- The affine simply-laced diagrams whose generalized Cartan matrix is `2I - A` for the adjacency
matrix `A` of the underlying simple graph, namely every diagram but `A₁`, whose two nodes carry a
double edge and whose matrix is the multiplicity-two `!![2, -2; -2, 2]`; see
`TauCeti.AffineDynkinType.cartanMatrix_A_one_ne_two_smul_one_sub_adjMatrix`. This is independent of
`TauCeti.AffineDynkinType.Valid`: the formula holds at the degenerate diagrams too, and a statement
that also needs those excluded assumes `Valid` separately. -/
def IsGraphical (t : AffineDynkinType) : Prop := t ≠ A 1

instance : DecidablePred IsGraphical := fun t ↦ inferInstanceAs (Decidable (t ≠ A 1))

/-- Graphicality unfolded: `TauCeti.AffineDynkinType.IsGraphical` is a `def` into `Prop`, so a
consumer outside this file needs this equation to read it. -/
theorem isGraphical_iff_ne_A_one {t : AffineDynkinType} : t.IsGraphical ↔ t ≠ A 1 := Iff.rfl

@[simp] lemma isGraphical_A {n : ℕ} : (A n).IsGraphical ↔ n ≠ 1 := by simp [IsGraphical]
@[simp] lemma isGraphical_D (n : ℕ) : (D n).IsGraphical := by simp [IsGraphical]
@[simp] lemma isGraphical_E6 : E6.IsGraphical := by simp [IsGraphical]
@[simp] lemma isGraphical_E7 : E7.IsGraphical := by simp [IsGraphical]
@[simp] lemma isGraphical_E8 : E8.IsGraphical := by simp [IsGraphical]

/-! ## The underlying graphs -/

/-- The edges of `Dₙ`, read on node numbers: the path `0 - 1 - ⋯ - (n-2)`, a leaf `n - 1`
attached at node `1`, and a leaf `n` attached at node `n - 3`. For `n = 4` the two attachment nodes
coincide, and the three clauses describe the four-leaf star. This is the *oriented* edge relation;
`TauCeti.AffineDynkinType.graph` symmetrizes it, and
`TauCeti.AffineDynkinType.graph_D_adj` reads the resulting adjacency back off. -/
private def dRel (n : ℕ) (i j : Fin (n + 1)) : Prop :=
  ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ n - 2) ∨
    ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 3 ∧ (j : ℕ) = n)

private instance (n : ℕ) : DecidableRel (dRel n) := fun i j ↦
  inferInstanceAs (Decidable (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ n - 2) ∨
    ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 3 ∧ (j : ℕ) = n)))

/-- The edges of `E₆ = T₃,₃,₃`: the trivalent node is `0`, and the three arms are `1, 2`, `3, 4`
and `5, 6`, numbered outwards. -/
private def e6Edges : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]

/-- The edges of `E₇ = T₂,₄,₄`: the trivalent node is `0`, and the three arms are `1`, `2, 3, 4`
and `5, 6, 7`, numbered outwards. -/
private def e7Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]

/-- The edges of `E₈ = T₂,₃,₆`: the trivalent node is `0`, and the three arms are `1`, `2, 3` and
`4, 5, 6, 7, 8`, numbered outwards. -/
private def e8Edges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

/-- The underlying simple graph of an affine simply-laced diagram, on the node set `Fin t.nodes`.

Only `A₁` is not determined by this graph: its generalized Cartan matrix has the off-diagonal
entry `-2`, recording a double edge, and the graph below is the single edge left after forgetting
that multiplicity. Every statement reading an entry of the Cartan matrix off the graph therefore
assumes `TauCeti.AffineDynkinType.IsGraphical`. -/
def graph : (t : AffineDynkinType) → SimpleGraph (Fin t.nodes)
  | .A n => SimpleGraph.cycleGraph (n + 1)
  | .D n => SimpleGraph.fromRel (dRel n)
  | .E6 => SimpleGraph.fromRel fun i j ↦ (i, j) ∈ e6Edges
  | .E7 => SimpleGraph.fromRel fun i j ↦ (i, j) ∈ e7Edges
  | .E8 => SimpleGraph.fromRel fun i j ↦ (i, j) ∈ e8Edges

@[simp] lemma graph_A (n : ℕ) : (A n).graph = SimpleGraph.cycleGraph (n + 1) := (rfl)

-- The edge data of the remaining diagrams is implementation detail, and private: only this
-- unfolding of `Dₙ` reads it back, and `graph_D_adj`, `graph_E6_adj`, `graph_E7_adj` and
-- `graph_E8_adj` are the adjacency handles a consumer needs. The decidability instance below
-- repeats the edge data rather than naming it, because an instance is exposed and an exposed
-- declaration may not mention a private one.
private lemma graph_D (n : ℕ) : (D n).graph = SimpleGraph.fromRel (dRel n) := (rfl)

instance : (t : AffineDynkinType) → DecidableRel t.graph.Adj
  | .A n => inferInstanceAs (DecidableRel (SimpleGraph.cycleGraph (n + 1)).Adj)
  | .D n => inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin (n + 1) ↦
      ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ n - 2) ∨
        ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 3 ∧ (j : ℕ) = n)).Adj)
  | .E6 => inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin 7 ↦
      (i, j) ∈ [((0 : Fin 7), (1 : Fin 7)), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]).Adj)
  | .E7 => inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin 8 ↦
      (i, j) ∈ [((0 : Fin 8), (1 : Fin 8)), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]).Adj)
  | .E8 => inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i j : Fin 9 ↦
      (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7),
        (7, 8)]).Adj)

/-- **Adjacency in the cycle `Ãₙ`**, as a condition on node numbers: consecutive numbers, together
with the edge joining the two ends `0` and `n`. -/
lemma graph_A_adj {n : ℕ} (hn : 1 ≤ n) (i j : Fin (A n).nodes) :
    (A n).graph.Adj i j ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      ((i : ℕ) = 0 ∧ (j : ℕ) = n) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = n) := by
  have hcycle : (A n).graph.Adj i j ↔ (SimpleGraph.cycleGraph (n + 1)).Adj i j := by rw [graph_A]
  rw [hcycle, TauCeti.cycleGraph_adj_iff_val (m := n + 1) (i := i) (j := j) (by omega)]
  omega

/-- **Adjacency in `Dₙ`**, as a condition on node numbers: consecutive numbers along the path
`0 - 1 - ⋯ - (n-2)`, the leaf `n - 1` at node `1`, and the leaf `n` at node `n - 3`, each in both
orientations. -/
@[simp] lemma graph_D_adj {n : ℕ} (hn : 4 ≤ n) {i j : Fin (n + 1)} :
    (D n).graph.Adj i j ↔
      ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ n - 2) ∨ ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ n - 2) ∨
        ((i : ℕ) = 1 ∧ (j : ℕ) = n - 1) ∨ ((j : ℕ) = 1 ∧ (i : ℕ) = n - 1) ∨
          ((i : ℕ) = n - 3 ∧ (j : ℕ) = n) ∨ ((j : ℕ) = n - 3 ∧ (i : ℕ) = n) := by
  rw [graph_D, SimpleGraph.fromRel_adj]
  simp only [dRel]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    exact ⟨by rintro rfl; omega, by omega⟩

/-- **Adjacency in `E₆ = T₃,₃,₃`**: the six edges, listed as the pairs of node numbers they join,
smaller number first. -/
@[simp] lemma graph_E6_adj (i j : Fin E6.nodes) : E6.graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (1 : ℕ)), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)] := by
  revert i j
  decide

/-- **Adjacency in `E₇ = T₂,₄,₄`**: the seven edges, listed as the pairs of node numbers they join,
smaller number first. -/
@[simp] lemma graph_E7_adj (i j : Fin E7.nodes) : E7.graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)] := by
  revert i j
  decide

/-- **Adjacency in `E₈ = T₂,₃,₆`**: the eight edges, listed as the pairs of node numbers they join,
smaller number first. -/
@[simp] lemma graph_E8_adj (i j : Fin E8.nodes) : E8.graph.Adj i j ↔
    (min (i : ℕ) (j : ℕ), max (i : ℕ) (j : ℕ)) ∈
      [((0 : ℕ), (1 : ℕ)), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)] := by
  revert i j
  decide

/-! ## Connectedness -/

/-- Connectedness of `Dₙ`. Node `k` with `1 ≤ k ≤ n - 2` is joined to `k - 1` along the path, node
`n - 1` is joined to node `1`, and node `n` is joined to node `n - 3`, so every node other than `0`
has a neighbour with a smaller number. -/
private theorem graph_D_connected {n : ℕ} (hn : 4 ≤ n) : (D n).graph.Connected := by
  refine connected_of_exists_adj_lt 0 fun i hi ↦ ?_
  replace hi : (i : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hi
  have hi' : (i : ℕ) < n + 1 := i.isLt
  -- In each branch the neighbour is named by its node number. The `hval` equations are `rfl`, and
  -- are stated only so that the `omega` calls after them can read that number off the `Fin.mk`.
  by_cases h1 : (i : ℕ) ≤ n - 2
  · have hlt : (i : ℕ) - 1 < n + 1 := by omega
    have hval : ((⟨(i : ℕ) - 1, hlt⟩ : Fin (n + 1)) : ℕ) = (i : ℕ) - 1 := rfl
    exact ⟨⟨(i : ℕ) - 1, hlt⟩, by omega, (graph_D_adj hn).2 (by omega)⟩
  · have hlt : (1 : ℕ) < n + 1 := by omega
    have hval : ((⟨1, hlt⟩ : Fin (n + 1)) : ℕ) = 1 := rfl
    have hlt3 : n - 3 < n + 1 := by omega
    have hval3 : ((⟨n - 3, hlt3⟩ : Fin (n + 1)) : ℕ) = n - 3 := rfl
    by_cases h2 : (i : ℕ) = n - 1
    · exact ⟨⟨1, hlt⟩, by omega, (graph_D_adj hn).2 (by omega)⟩
    · exact ⟨⟨n - 3, hlt3⟩, by omega, (graph_D_adj hn).2 (by omega)⟩

/-- **Every valid affine simply-laced diagram is connected.** Validity is needed: the degenerate
constructors outside `TauCeti.AffineDynkinType.Valid`, such as `D 2`, are disconnected. -/
theorem graph_connected {t : AffineDynkinType} (ht : t.Valid) : t.graph.Connected := by
  cases t with
  | A n => exact (graph_A n) ▸ SimpleGraph.connected_cycleGraph_add_one
  | D n => exact graph_D_connected ht
  | E6 => exact connected_of_exists_adj_lt 0 (by decide)
  | E7 => exact connected_of_exists_adj_lt 0 (by decide)
  | E8 => exact connected_of_exists_adj_lt 0 (by decide)

/-- Every node of a valid affine simply-laced diagram has a neighbour: the diagram is connected
and has at least two nodes. -/
theorem exists_adj_graph {t : AffineDynkinType} (ht : t.Valid) (i : Fin t.nodes) :
    ∃ j, t.graph.Adj i j := by
  have : Nontrivial (Fin t.nodes) := Fin.nontrivial_iff_two_le.mpr (by
    cases t <;> simp only [Valid, nodes] at ht ⊢ <;> omega)
  exact (graph_connected ht).preconnected.exists_adj_of_nontrivial i

/-- Any graph containing a copy of a valid affine simply-laced diagram has at least two
vertices: a valid diagram has an edge, and a copy is injective on vertices. -/
theorem nontrivial_of_graph_isContained {t : AffineDynkinType} {V : Type*} {G : SimpleGraph V}
    (ht : t.Valid) (hG : t.graph ⊑ G) : Nontrivial V := by
  obtain ⟨f⟩ := hG
  obtain ⟨_, hj⟩ := t.exists_adj_graph ht ⟨0, t.nodes_pos⟩
  have : Nontrivial (Fin t.nodes) := hj.nontrivial
  exact f.injective.nontrivial

/-! ## Bipartiteness of the exceptional diagrams -/

/-- **The affine diagram `E₆` is bipartite**: its arms `1, 2`, `3, 4` and `5, 6` alternate from the
trivalent node `0`. -/
theorem isBipartite_graph_E6 : E6.graph.IsBipartite :=
  ⟨Coloring.mk (![0, 1, 0, 1, 0, 1, 0] : Fin 7 → Fin 2)
    (@fun v w ↦ by
      revert v w
      simp only [graph_E6_adj]
      simp only [nodes_E6]
      decide)⟩

/-- **The affine diagram `E₇` is bipartite**: its arms `1`, `2, 3, 4` and `5, 6, 7` alternate from
the trivalent node `0`. -/
theorem isBipartite_graph_E7 : E7.graph.IsBipartite :=
  ⟨Coloring.mk (![0, 1, 1, 0, 1, 1, 0, 1] : Fin 8 → Fin 2)
    (@fun v w ↦ by
      revert v w
      simp only [graph_E7_adj]
      simp only [nodes_E7]
      decide)⟩

/-- **The affine diagram `E₈` is bipartite**: its arms `1`, `2, 3` and `4, 5, 6, 7, 8` alternate
from the trivalent node `0`. -/
theorem isBipartite_graph_E8 : E8.graph.IsBipartite :=
  ⟨Coloring.mk (![0, 1, 1, 0, 1, 0, 1, 0, 1] : Fin 9 → Fin 2)
    (@fun v w ↦ by
      revert v w
      simp only [graph_E8_adj]
      simp only [nodes_E8]
      decide)⟩

/-- The affine diagram `Dₙ` is bipartite: the path `0 - 1 - ⋯ - (n - 2)` is coloured by parity,
and the leaves `n - 1` at node `1` and `n` at node `n - 3` take the other colour. -/
theorem isBipartite_graph_D {n : ℕ} (hn : 4 ≤ n) : (D n).graph.IsBipartite := by
  refine ⟨.mk (fun i ↦ ⟨if (i : ℕ) ≤ n - 2 then (i : ℕ) % 2 else if (i : ℕ) = n - 1 then 0
    else n % 2, by split_ifs <;> omega⟩) fun {i j} h ↦ ?_⟩
  have hij := (graph_D_adj hn (i := i) (j := j)).1 h
  simp only [ne_eq, Fin.mk.injEq]
  split_ifs <;> omega

/-! ## The graph determines the diagram -/

section GraphIso

open Finset

/-- A cycle `Ãₙ` with `n ≥ 2` has no leaf. -/
private lemma card_filter_degree_A_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    #{v | (A n).graph.degree v = 1} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (A (m + 2)).graph ≃g cycleGraph (m + 3) := by rw [graph_A]; exact .refl
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ ↦ ?_)
  rw [← e.degree_eq v, cycleGraph_degree_three_le]
  omega

/-- Node `0` is a leaf of affine `Dₙ`, attached to node `1`. -/
private lemma card_filter_degree_D_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < #{v | (D n).graph.degree v = 1} := by
  refine card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, degree_eq_one_iff_existsUnique_adj.2 ?_⟩⟩
  refine ⟨⟨1, by simp; omega⟩, (graph_D_adj hn).2 (by simp; omega), fun j hj ↦ ?_⟩
  replace hj := (graph_D_adj hn).1 hj
  ext
  simp only [Fin.val_zero] at hj ⊢
  omega

/-- Affine `D₆`, `D₇` and `D₈` have two trivalent nodes. -/
private lemma card_filter_degree_D_eq_two {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8) :
    #{v | (D n).graph.degree v = 3} = 2 := by
  -- `graph_D_adj` is stated on `Fin (n + 1)`; this restatement on `Fin (D n).nodes` lets `simp`
  -- match the adjacency in the goal.
  have h (i j : Fin (D n).nodes) := graph_D_adj (n := n) (i := i) (j := j) (by omega)
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, h]
  rcases hn with rfl | rfl | rfl <;> decide

/-- Affine `E₆` has three leaves and one trivalent node. -/
private lemma card_filter_degree_E6 :
    #{v | E6.graph.degree v = 1} = 3 ∧ #{v | E6.graph.degree v = 3} = 1 := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, graph_E6_adj]
  decide

/-- Affine `E₇` has three leaves and one trivalent node. -/
private lemma card_filter_degree_E7 :
    #{v | E7.graph.degree v = 1} = 3 ∧ #{v | E7.graph.degree v = 3} = 1 := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, graph_E7_adj]
  decide

/-- Affine `E₈` has three leaves and one trivalent node. -/
private lemma card_filter_degree_E8 :
    #{v | E8.graph.degree v = 1} = 3 ∧ #{v | E8.graph.degree v = 3} = 1 := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, graph_E8_adj]
  decide

/-- **The graph determines a valid affine diagram.** If two valid affine simply-laced diagrams
have isomorphic graphs, they are equal. This includes `Ã₁`, the only valid diagram on two nodes,
although its graph forgets its double edge. Validity is needed: the degenerate `A 0` and `D 0`
both have a single node. -/
theorem eq_of_graph_iso {t t' : AffineDynkinType} (ht : t.Valid) (ht' : t'.Valid)
    (e : t.graph ≃g t'.graph) : t = t' := by
  -- The numbers of nodes, of leaves and of trivalent nodes tell the graphs apart: a cycle on at
  -- least three nodes has no leaf, affine `Dₙ` has a leaf, and at seven, eight and nine nodes
  -- affine `Dₙ` has two trivalent nodes where affine `E₆`, `E₇` and `E₈` have one.
  have hnodes : t.nodes = t'.nodes := by simpa using Fintype.card_congr e.toEquiv
  have hcard (k : ℕ) : #{v | t.graph.degree v = k} = #{v | t'.graph.degree v = k} :=
    card_equiv e.toEquiv fun v ↦ by simp
  have hleaf := hcard 1
  have hfork := hcard 3
  obtain ⟨hE6₁, hE6₃⟩ := card_filter_degree_E6
  obtain ⟨hE7₁, hE7₃⟩ := card_filter_degree_E7
  obtain ⟨hE8₁, hE8₃⟩ := card_filter_degree_E8
  rcases t with n | n | _ | _ | _ <;> rcases t' with m | m | _ | _ | _ <;>
    simp only [valid_A, valid_D, nodes_A, nodes_D, nodes_E6, nodes_E7, nodes_E8,
      Nat.add_right_cancel_iff, A.injEq, D.injEq] at ht ht' hnodes ⊢
  all_goals first
    | omega
    | have := card_filter_degree_A_eq_zero (n := n) (by omega)
      first
        | omega
        | have := card_filter_degree_D_pos (n := m) (by omega); omega
    | have := card_filter_degree_A_eq_zero (n := m) (by omega)
      first
        | omega
        | have := card_filter_degree_D_pos (n := n) (by omega); omega
    | have := card_filter_degree_D_eq_two (n := n) (by omega); omega
    | have := card_filter_degree_D_eq_two (n := m) (by omega); omega

end GraphIso

/-! ## The generalized Cartan matrix -/

/-- The generalized Cartan matrix of an affine simply-laced diagram: `2I - A` for the adjacency
matrix `A` of the underlying graph, except at `A₁`, whose two nodes carry a double edge and whose
matrix is `!![2, -2; -2, 2]`. `E₈` is not spelled out either but taken from Mathlib, as the
relabelling of the generalized `CartanMatrix.E 9` that exchanges the two trivalent nodes; this is
the same matrix, and `TauCeti.AffineDynkinType.cartanMatrix_eq_graphCartanMatrix` covers it like
every other diagram. -/
def cartanMatrix (t : AffineDynkinType) : Matrix (Fin t.nodes) (Fin t.nodes) ℤ :=
  match t with
  | .A 1 => !![2, -2; -2, 2]
  | .E8 => (CartanMatrix.E 9).submatrix (Equiv.swap 0 3) (Equiv.swap 0 3)
  | x => (2 : ℤ) • (1 : Matrix (Fin x.nodes) (Fin x.nodes) ℤ) - x.graph.adjMatrix ℤ

@[simp] lemma cartanMatrix_A_one : (A 1).cartanMatrix = !![2, -2; -2, 2] := (rfl)

/-- The entries of the `A₁` Cartan matrix: `2` on the diagonal, and the multiplicity-two `-2` off
it. Reading the matrix literal of `TauCeti.AffineDynkinType.cartanMatrix_A_one` entry by entry
takes a `fin_cases` on both indices, and the body of `TauCeti.AffineDynkinType.cartanMatrix` is
not exposed, so `decide` cannot do it outside this file. -/
@[simp]
lemma cartanMatrix_A_one_apply (i j : Fin (A 1).nodes) :
    (A 1).cartanMatrix i j = if i = j then 2 else -2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Away from `A₁`, the generalized Cartan matrix is the matrix `2I - A` of the underlying
graph**, the degenerate diagrams outside `TauCeti.AffineDynkinType.Valid` included. This is what
carries the general results about `SimpleGraph.graphCartanMatrix` over to the diagrams.
At `E₈` it is
where Mathlib's numbering of `CartanMatrix.E 9` is matched up with the numbering of this file. -/
lemma cartanMatrix_eq_graphCartanMatrix {t : AffineDynkinType} (ht : t.IsGraphical) :
    t.cartanMatrix = SimpleGraph.graphCartanMatrix t.graph ℤ := by
  rw [SimpleGraph.graphCartanMatrix_eq_two_smul_one_sub_adjMatrix]
  cases t with
  | A n =>
      match n with
      | 0 => rfl
      | 1 => exact absurd rfl ht
      | (m + 2) => rfl
  | D n => rfl
  | E6 => rfl
  | E7 => rfl
  | E8 => ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The entries of the generalized Cartan matrix away from `A₁`: `2` on the diagonal, `-1` at an
edge and `0` otherwise. -/
lemma cartanMatrix_apply {t : AffineDynkinType} (ht : t.IsGraphical) (i j : Fin t.nodes) :
    t.cartanMatrix i j = if i = j then 2 else if t.graph.Adj i j then -1 else 0 := by
  rw [cartanMatrix_eq_graphCartanMatrix ht, SimpleGraph.graphCartanMatrix_apply]

/-- The diagonal entries of the generalized Cartan matrix are `2`, `A₁` included. -/
@[simp] lemma cartanMatrix_apply_same (t : AffineDynkinType) (i : Fin t.nodes) :
    t.cartanMatrix i i = 2 := by
  by_cases h : t = A 1
  · subst h
    revert i
    decide
  · rw [cartanMatrix_apply h]
    simp

/-- Away from `A₁`, an edge of the diagram contributes the entry `-1`. At `A₁` the single edge
contributes `-2`. -/
lemma cartanMatrix_apply_of_adj {t : AffineDynkinType} (ht : t.IsGraphical) {i j : Fin t.nodes}
    (h : t.graph.Adj i j) : t.cartanMatrix i j = -1 := by
  simp [cartanMatrix_apply ht, h, h.ne]

/-- Two distinct non-adjacent nodes contribute the entry `0`. -/
lemma cartanMatrix_apply_of_not_adj {t : AffineDynkinType} {i j : Fin t.nodes} (hij : i ≠ j)
    (h : ¬ t.graph.Adj i j) : t.cartanMatrix i j = 0 := by
  by_cases ht : t = A 1
  · subst t
    rw [graph_A, SimpleGraph.cycleGraph_two_eq_top] at h
    exact (h ((SimpleGraph.top_adj i j).2 hij)).elim
  · simp [cartanMatrix_apply ht, hij, h]

/-- Every off-diagonal entry of the generalized Cartan matrix is nonpositive, `A₁` included. -/
lemma cartanMatrix_apply_le_zero_of_ne (t : AffineDynkinType) {i j : Fin t.nodes} (hij : i ≠ j) :
    t.cartanMatrix i j ≤ 0 := by
  by_cases ht : t = A 1
  · subst ht
    rw [cartanMatrix_A_one_apply]
    split_ifs with h
    · exact absurd h hij
    · omega
  by_cases h : t.graph.Adj i j
  · rw [cartanMatrix_apply_of_adj ht h]
    omega
  · rw [cartanMatrix_apply_of_not_adj hij h]

open Fin.CommRing in
/-- The entries of the affine `Aₘ` generalized Cartan matrix (`1 ≤ m`) in cyclic `ZMod (m + 1)`
coordinates: `2` on the diagonal, minus `1` for each cyclic neighbour (which combine to `-2`
when `m = 1`). -/
theorem cartanMatrix_A_apply_finEquiv {m : ℕ} (hm : 1 ≤ m) (i j : Fin (m + 1)) :
    (A m).cartanMatrix i j =
      2 * (if i = j then 1 else 0) -
        (if ZMod.finEquiv (m + 1) j = ZMod.finEquiv (m + 1) i + 1 then 1 else 0) -
        (if ZMod.finEquiv (m + 1) j = ZMod.finEquiv (m + 1) i - 1 then 1 else 0) := by
  rcases m with _ | _ | m
  · omega
  · have hA1 : (A 1).cartanMatrix i j = if i = j then 2 else -2 :=
      cartanMatrix_A_one_apply i j
    rw [hA1]
    fin_cases i <;> fin_cases j <;> decide
  · have hg : (A (m + 2)).IsGraphical := by simp [isGraphical_iff_ne_A_one]
    let e := ZMod.finEquiv (m + 3)
    have hnext : j - i = 1 ↔ e j = e i + 1 := by
      rw [← e.injective.eq_iff, map_sub, map_one, sub_eq_iff_eq_add, add_comm 1 (e i)]
    have hprev : i - j = 1 ↔ e j = e i - 1 := by
      rw [← e.injective.eq_iff, map_sub, map_one, sub_eq_iff_eq_add, eq_sub_iff_add_eq,
        add_comm 1 (e j), eq_comm]
    have hcycle : (A (m + 2)).graph.Adj i j ↔ (SimpleGraph.cycleGraph (m + 3)).Adj i j := by
      rw [graph_A]
    have hadj : (A (m + 2)).graph.Adj i j ↔ e j = e i + 1 ∨ e j = e i - 1 := by
      rw [hcycle, SimpleGraph.cycleGraph_adj, hnext, hprev, or_comm]
    by_cases hij : i = j
    · subst j
      have hn : e i ≠ e i + 1 := fun h ↦
        ZMod.zero_ne_one' (m + 1) (add_left_cancel (h.symm.trans (add_zero (e i)).symm)).symm
      have hp : e i ≠ e i - 1 := fun h ↦ hn (eq_sub_iff_add_eq.mp h).symm
      have hdiag : (A (m + 2)).cartanMatrix i i = 2 := cartanMatrix_apply_same (A (m + 2)) i
      rw [hdiag]
      simp [e, hn, hp]
    · have hsep : e i + 1 ≠ e i - 1 := by
        simp only [sub_eq_add_neg, ne_eq, add_right_inj]
        intro h
        exact absurd h.symm (by simp [ZMod.neg_one_eq_one_iff])
      by_cases hn : e j = e i + 1
      · have hval : (A (m + 2)).cartanMatrix i j = -1 :=
          cartanMatrix_apply_of_adj hg (hadj.mpr (.inl hn))
        rw [hval]
        simp [e, hij, hn, hsep]
      · by_cases hp : e j = e i - 1
        · have hval : (A (m + 2)).cartanMatrix i j = -1 :=
            cartanMatrix_apply_of_adj hg (hadj.mpr (.inr hp))
          rw [hval]
          simp [e, hij, hp, hsep.symm]
        · have hval : (A (m + 2)).cartanMatrix i j = 0 :=
            cartanMatrix_apply_of_not_adj hij (hadj.not.mpr (by simp [hn, hp]))
          rw [hval]
          simp [e, hij, hn, hp]

open scoped Classical in
/-- The affine `E₆` Cartan matrix entries, with the conditional indexed by `Fin 7`: the Cartan API
is indexed by `Fin E6.nodes`, whose implicit decidability instance is opaque outside its
module, so adjacency is decided classically. -/
lemma cartanMatrix_E6_apply (i j : Fin 7) : E6.cartanMatrix i j =
    if i = j then 2 else if E6.graph.Adj i j then -1 else 0 := by
  convert cartanMatrix_apply isGraphical_E6 i j using 1
  split_ifs <;> first | rfl | contradiction

/-- The generalized Cartan matrix of an affine simply-laced diagram is symmetric, `A₁` included:
away from `A₁` the matrix is `2I - A` and an adjacency matrix is symmetric, while at `A₁` the
explicit multiplicity-two matrix `!![2, -2; -2, 2]` is symmetric outright. -/
lemma isSymm_cartanMatrix (t : AffineDynkinType) : t.cartanMatrix.IsSymm := by
  by_cases h : t = A 1
  · subst h
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> decide
  · rw [cartanMatrix_eq_graphCartanMatrix h]
    exact SimpleGraph.isSymm_graphCartanMatrix _

/-- **The graph of an affine simply-laced diagram is the diagram of its generalized Cartan
matrix**, `A₁` included: the double edge there still shows up as a pair of nonzero entries. This is
what carries the general results about `TauCeti.diagramGraph` over to `graph`. -/
theorem graph_eq_diagramGraph_cartanMatrix (t : AffineDynkinType) :
    t.graph = diagramGraph t.cartanMatrix := by
  by_cases h : t = A 1
  · subst h
    ext i j
    revert i j
    decide
  · ext i j
    rw [diagramGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_, ?_⟩, fun ⟨hne, h1, _⟩ ↦ ?_⟩
    · rw [cartanMatrix_apply_of_adj h hadj]; norm_num
    · rw [cartanMatrix_apply_of_adj h hadj.symm]; norm_num
    · by_contra hadj
      rw [cartanMatrix_apply_of_not_adj hne hadj] at h1
      exact h1 rfl

/-- **The `A₁` Cartan matrix is not `2I` minus a simple-graph adjacency matrix.** Its off-diagonal
entry is `-2`, while `2I - A` has off-diagonal entries `0` and `-1` for the adjacency matrix `A`
of any simple graph. This is why every statement above reading an entry of `cartanMatrix` off
`graph` assumes `TauCeti.AffineDynkinType.IsGraphical`. -/
theorem cartanMatrix_A_one_ne_two_smul_one_sub_adjMatrix (G : SimpleGraph (Fin (A 1).nodes))
    [DecidableRel G.Adj] : (A 1).cartanMatrix ≠ (2 : ℤ) • 1 - G.adjMatrix ℤ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hL : (A 1).cartanMatrix 0 1 = -2 := by decide
  rw [hL] at h01
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply] at h01
  split_ifs at h01 <;> omega

/-- **Affine `E₈` is Mathlib's `CartanMatrix.E 9`**, whose generalized `E`-family continues the
`E` diagram past the finite range: this is how `TauCeti.AffineDynkinType.cartanMatrix` defines it.
The relabelling is the transposition exchanging the trivalent node, numbered `0` here and `3`
there; the arms of `1`, `2` and `5` nodes then match up. -/
theorem cartanMatrix_E8_eq_submatrix_cartanMatrix_E :
    E8.cartanMatrix = (CartanMatrix.E 9).submatrix (Equiv.swap 0 3) (Equiv.swap 0 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! ## The marks and the null vector -/

/-- The marks of `Dₙ`: `2` at each interior path node `1, …, n - 3` and `1` at each of the four
leaves `0`, `n - 2`, `n - 1` and `n`. -/
private def dMarks (n : ℕ) (i : Fin (n + 1)) : ℤ :=
  if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 3 then 2 else 1

/-- The **marks** of an affine simply-laced diagram: a positive integer vector `δ`, normalized so
that `δ` is `1` at `TauCeti.AffineDynkinType.affineNode`. For a valid type it is killed by the
generalized Cartan matrix (`TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero`), and for
a valid type away from `A₁` this is the local balance condition
`2 δᵢ = ∑_{j ∼ i} δⱼ` at every node. -/
def marks : (t : AffineDynkinType) → Fin t.nodes → ℤ
  | .A _ => fun _ ↦ 1
  | .D n => dMarks n
  | .E6 => ![3, 2, 1, 2, 1, 2, 1]
  | .E7 => ![4, 2, 3, 2, 1, 3, 2, 1]
  | .E8 => ![6, 3, 4, 2, 5, 4, 3, 2, 1]

@[simp] lemma marks_A_apply (n : ℕ) (i : Fin (A n).nodes) : (A n).marks i = 1 := (rfl)

/-- The marks of `Dₙ` node by node: `2` on the interior of the path, `1` on the four leaves. -/
@[simp] lemma marks_D_apply (n : ℕ) (i : Fin (D n).nodes) :
    (D n).marks i = if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 3 then 2 else 1 := (rfl)

@[simp] lemma marks_E6 : E6.marks = ![3, 2, 1, 2, 1, 2, 1] := (rfl)
@[simp] lemma marks_E7 : E7.marks = ![4, 2, 3, 2, 1, 3, 2, 1] := (rfl)
@[simp] lemma marks_E8 : E8.marks = ![6, 3, 4, 2, 5, 4, 3, 2, 1] := (rfl)

/-- The **affine node** of an affine simply-laced diagram: the distinguished node at which the
marks are normalized to `1` (`TauCeti.AffineDynkinType.marks_affineNode`). -/
def affineNode : (t : AffineDynkinType) → Fin t.nodes
  | .A _ => 0
  | .D _ => 0
  | .E6 => 2
  | .E7 => 4
  | .E8 => 8

@[simp] lemma affineNode_A (n : ℕ) : (A n).affineNode = 0 := (rfl)
@[simp] lemma affineNode_D (n : ℕ) : (D n).affineNode = 0 := (rfl)
@[simp] lemma affineNode_E6 : E6.affineNode = 2 := (rfl)
@[simp] lemma affineNode_E7 : E7.affineNode = 4 := (rfl)
@[simp] lemma affineNode_E8 : E8.affineNode = 8 := (rfl)

/-- Every mark is positive. -/
lemma marks_pos {t : AffineDynkinType} (i : Fin t.nodes) : 0 < t.marks i := by
  cases t with
  | A n => simp
  | D n => rw [marks_D_apply]; split_ifs <;> norm_num
  | E6 => revert i; decide
  | E7 => revert i; decide
  | E8 => revert i; decide

/-- The marks are positive, so each is the cast of its natural-number truncation. -/
theorem natCast_toNat_marks (t : AffineDynkinType) (i : Fin t.nodes) :
    ((t.marks i).toNat : ℤ) = t.marks i :=
  Int.toNat_of_nonneg (marks_pos i).le

/-- The marks are normalized to be `1` at the affine node. -/
@[simp] lemma marks_affineNode (t : AffineDynkinType) : t.marks t.affineNode = 1 := by
  cases t with
  | A n => rfl
  | D n => simp
  | E6 => decide
  | E7 => decide
  | E8 => decide

/-! ### The local balance condition -/

/-- Rewriting a sum over the neighbours of `i` as a sum over an explicitly listed set. -/
private lemma sum_neighborFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : V → ℤ) (i : V) (s : Finset V) (hs : ∀ j, G.Adj i j ↔ j ∈ s) :
    ∑ j ∈ G.neighborFinset i, f j = ∑ j ∈ s, f j := by
  refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
  rw [SimpleGraph.mem_neighborFinset, hs]

/-- The sum of the marks of `Dₙ` over the neighbours of a node, once those neighbours have been
listed. Each of the seven node roles below supplies its own list and reads the resulting sum off
with `omega`; this is the step they share. -/
private lemma sum_dMarks_of_adj_iff {n : ℕ} (i : Fin (n + 1)) (l : List (Fin (n + 1)))
    (hl : l.Nodup) (hs : ∀ j, (SimpleGraph.fromRel (dRel n)).Adj i j ↔ j ∈ l) :
    ∑ j ∈ (SimpleGraph.fromRel (dRel n)).neighborFinset i, dMarks n j = (l.map (dMarks n)).sum := by
  rw [sum_neighborFinset_eq _ i l.toFinset (by simpa using hs), List.sum_toFinset _ hl]

/-- **The local balance condition for `Dₙ`**: at every node the marks of the neighbours sum to
twice the mark of the node. The seven cases are the leaf `0`, the branch node `1`, an interior path
node, the branch node `n - 3`, and the three remaining leaves `n - 2`, `n - 1` and `n`; the star
`D₄`, where the two branch nodes coincide, is checked separately. -/
private lemma sum_dMarks_neighborFinset {n : ℕ} (hn : 4 ≤ n) (i : Fin (n + 1)) :
    ∑ j ∈ (SimpleGraph.fromRel (dRel n)).neighborFinset i, dMarks n j = 2 * dMarks n i := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · revert i; decide
  have hi : (i : ℕ) < n + 1 := i.isLt
  have balance_of_neighbor_list (l : List (Fin (n + 1))) (hl : l.Nodup)
      (hs : ∀ j, (SimpleGraph.fromRel (dRel n)).Adj i j ↔ j ∈ l)
      (h2 : (l.map (dMarks n)).sum = 2 * dMarks n i) :
      ∑ j ∈ (SimpleGraph.fromRel (dRel n)).neighborFinset i, dMarks n j = 2 * dMarks n i :=
    (sum_dMarks_of_adj_iff i l hl hs).trans h2
  -- The node roles, in order: the leaf `0`, the branch node `1`, an interior path node, the
  -- branch node `n - 3`, and the leaves `n - 2`, `n - 1` and `n`; each supplies its neighbours.
  rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n - 4) ∨
      (i : ℕ) = n - 3 ∨ (i : ℕ) = n - 2 ∨ (i : ℕ) = n - 1 ∨ (i : ℕ) = n) with
    h | h | h | h | h | h | h <;>
  [refine balance_of_neighbor_list [⟨1, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨n - 3, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨1, by omega⟩] ?_ ?_ ?_;
    refine balance_of_neighbor_list [⟨n - 3, by omega⟩] ?_ ?_ ?_]
  -- The three side goals of each role: its adjacency, the sum of the marks, the list is `Nodup`.
  all_goals first
    | (intro j
       rw [← graph_D, graph_D_adj hn]
       simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
       omega)
    | (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dMarks]
       split_ifs <;> omega)
    | (simp [Fin.ext_iff]; omega)
    | simp [Fin.ext_iff]

/-- The local balance condition for `Aₙ`: every node of a cycle on at least three nodes has two
neighbours, and every mark of `Aₙ` is `1`. -/
private lemma sum_one_neighborFinset_cycleGraph {m : ℕ} (i : Fin (m + 3)) :
    ∑ _j ∈ (SimpleGraph.cycleGraph (m + 3)).neighborFinset i, (1 : ℤ) = 2 * 1 := by
  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.cycleGraph_degree_three_le]
  norm_num

/-- **The marks satisfy the local balance condition**: at every valid diagram other than `A₁`,
twice the mark of a node is the sum of the marks of its neighbours. Validity is needed as well as
graphicality here: at the degenerate `A₀` the single node has no neighbour at all, while its mark
is `1`. -/
theorem sum_marks_neighborFinset_eq_two_mul {t : AffineDynkinType} (ht : t.Valid)
    (hg : t.IsGraphical) (i : Fin t.nodes) :
    ∑ j ∈ t.graph.neighborFinset i, t.marks j = 2 * t.marks i := by
  cases t with
  | A n =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
        simp only [valid_A] at ht
        simp only [isGraphical_A] at hg
        exact ⟨n - 2, by omega⟩
      exact sum_one_neighborFinset_cycleGraph i
  | D n => exact sum_dMarks_neighborFinset ht i
  | E6 => revert i; decide
  | E7 => revert i; decide
  | E8 => revert i; decide

/-- **The marks are a null vector of the generalized Cartan matrix**: `Cδ = 0`. Together with
`TauCeti.AffineDynkinType.marks_pos` and `TauCeti.AffineDynkinType.marks_affineNode` this exhibits
the radical direction of an affine simply-laced diagram, normalized at the affine node. -/
theorem cartanMatrix_mulVec_marks_eq_zero {t : AffineDynkinType} (ht : t.Valid) :
    t.cartanMatrix *ᵥ t.marks = 0 := by
  by_cases h : t = A 1
  · subst h; decide
  · rw [cartanMatrix_eq_graphCartanMatrix h]
    exact SimpleGraph.graphCartanMatrix_mulVec_eq_zero _ (sum_marks_neighborFinset_eq_two_mul ht h)

/-- **The marks are a null vector of the generalized Cartan matrix over any ring**: `Cδ = 0` for a
valid type, with the matrix and the marks cast to `R`. -/
theorem cartanMatrix_map_mulVec_marks_eq_zero {R : Type*} [NonAssocRing R] {t : AffineDynkinType}
    (ht : t.Valid) : t.cartanMatrix.map (Int.cast : ℤ → R) *ᵥ (fun k ↦ (t.marks k : R)) = 0 := by
  funext k
  have h := RingHom.map_mulVec (Int.castRingHom R) t.cartanMatrix t.marks k
  rw [cartanMatrix_mulVec_marks_eq_zero ht] at h
  simpa [Function.comp_def] using h.symm

end AffineDynkinType

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} {G : SimpleGraph V}

/-- **A graph with a cycle contains an affine diagram `Ãₙ`**, the cycle on `n + 1 ≥ 3` nodes. -/
theorem exists_isContained_affineDynkinType_A_of_not_isAcyclic (hG : ¬ G.IsAcyclic) :
    ∃ n, 2 ≤ n ∧ (AffineDynkinType.A n).graph ⊑ G := by
  rw [isAcyclic_iff_free_cycleGraph] at hG
  push Not at hG
  obtain ⟨n, hn, hc⟩ := hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨m, by omega, by rwa [AffineDynkinType.graph_A]⟩

end SimpleGraph
