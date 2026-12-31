/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.IncidenceGraph
public import TauCeti.Combinatorics.Enumerative.Rook.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

/-!
# Rook numbers as matching numbers

The cells of a board `B : Finset (α × β)` are the edges of a bipartite graph `B.boardGraph` on the
disjoint union `α ⊕ β` of the rows and the columns: the cell `(a, b)` joins the row `a` to the
column `b`. Two distinct cells attack each other exactly when the corresponding edges share a
vertex, so the placements of `k` nonattacking rooks on `B` are the matchings of `B.boardGraph` with
`k` edges. Rook numbers are therefore matching numbers of bipartite graphs, and results on
matchings apply to them.

## Main definitions

* `Finset.boardGraph B`: the bipartite graph of the board `B`, on its rows and columns.

## Main results

* `Finset.edgeSet_boardGraph`: the edges of `B.boardGraph` are the pairs `{a, b}` for the cells
  `(a, b)` of `B`.
* `Finset.boardGraph_le_boardGraph`: inclusion of boards is inclusion of their graphs.
* `Finset.boardGraph_map_prodMap`, `Finset.boardGraph_map_prodComm`: relabelling the rows and the
  columns, or exchanging them, does the same to the vertices of the graph.
* `Finset.rookNumber_eq_matchingCount`: the rook number `r_k(B)` is the number of matchings of
  `B.boardGraph` with `k` edges.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3.
* I. Kaplansky and J. Riordan, *The problem of the rooks and its applications*, Duke Math. J. 13
  (1946), 259–268.
-/

public section

open SimpleGraph TauCeti.Design

namespace Finset

variable {α β α' β' : Type*}

/-! ### The graph of a board -/

/-- The bipartite graph of a board `B`: its vertices are the rows and the columns, and the row `a`
is adjacent to the column `b` when `(a, b)` is a cell of `B`. It is the incidence graph of the
relation `(a, b) ∈ B`. -/
def boardGraph (B : Finset (α × β)) : SimpleGraph (α ⊕ β) :=
  incidenceGraph fun a b ↦ (a, b) ∈ B

theorem boardGraph_def (B : Finset (α × β)) :
    B.boardGraph = incidenceGraph fun a b ↦ (a, b) ∈ B :=
  (rfl)

instance [DecidableEq α] [DecidableEq β] (B : Finset (α × β)) : DecidableRel B.boardGraph.Adj :=
  inferInstanceAs (DecidableRel (incidenceGraph fun a b ↦ (a, b) ∈ B).Adj)

/-- A row and a column are adjacent if and only if their common cell is in the board. -/
@[simp]
theorem boardGraph_adj_inl_inr {B : Finset (α × β)} {a : α} {b : β} :
    B.boardGraph.Adj (.inl a) (.inr b) ↔ (a, b) ∈ B :=
  incidenceGraph_adj_inl_inr a b

/-- A column and a row are adjacent if and only if their common cell is in the board. -/
@[simp]
theorem boardGraph_adj_inr_inl {B : Finset (α × β)} {a : α} {b : β} :
    B.boardGraph.Adj (.inr b) (.inl a) ↔ (a, b) ∈ B :=
  incidenceGraph_adj_inr_inl b a

/-- No two rows are adjacent. -/
@[simp]
theorem boardGraph_not_adj_inl_inl {B : Finset (α × β)} {a a' : α} :
    ¬B.boardGraph.Adj (.inl a) (.inl a') :=
  incidenceGraph_not_adj_inl_inl a a'

/-- No two columns are adjacent. -/
@[simp]
theorem boardGraph_not_adj_inr_inr {B : Finset (α × β)} {b b' : β} :
    ¬B.boardGraph.Adj (.inr b) (.inr b') :=
  incidenceGraph_not_adj_inr_inr b b'

/-- The edges of the graph of a board join the row and the column of each of its cells. -/
theorem edgeSet_boardGraph (B : Finset (α × β)) :
    B.boardGraph.edgeSet = (fun c : α × β ↦ s(.inl c.1, .inr c.2)) '' (B : Set (α × β)) := by
  rw [boardGraph_def, edgeSet_incidenceGraph]
  simp

/-- The graph of a board is bipartite, with the rows and the columns as its two sides. -/
theorem isBipartite_boardGraph (B : Finset (α × β)) : B.boardGraph.IsBipartite :=
  isBipartite_incidenceGraph _

/-- One board is contained in another if and only if its graph is. -/
@[simp]
theorem boardGraph_le_boardGraph {B B' : Finset (α × β)} :
    B.boardGraph ≤ B'.boardGraph ↔ B ⊆ B' := by
  simp [boardGraph_def, subset_iff]

@[gcongr]
alias ⟨_, boardGraph_mono⟩ := boardGraph_le_boardGraph

/-- A board is determined by its graph. -/
@[simp]
theorem boardGraph_inj {B B' : Finset (α × β)} : B.boardGraph = B'.boardGraph ↔ B = B' := by
  simp [le_antisymm_iff]

/-- The graph of the empty board has no edges. -/
@[simp]
theorem boardGraph_empty : (∅ : Finset (α × β)).boardGraph = ⊥ := by
  rw [boardGraph_def, ← incidenceGraph_bot, incidenceGraph_inj]
  ext
  simp

/-- The graph of the board of all cells is the complete bipartite graph. -/
@[simp]
theorem boardGraph_univ [Fintype α] [Fintype β] :
    (univ : Finset (α × β)).boardGraph = completeBipartiteGraph α β := by
  rw [boardGraph_def, ← incidenceGraph_top, incidenceGraph_inj]
  ext
  simp

/-- Relabelling the rows and the columns of a board injectively relabels the vertices of its
graph. -/
@[simp]
theorem boardGraph_map_prodMap (f : α ↪ α') (g : β ↪ β') (B : Finset (α × β)) :
    (B.map (f.prodMap g)).boardGraph = B.boardGraph.map (Sum.map f g) := by
  rw [boardGraph_def, boardGraph_def, ← incidenceGraph_relationMap, incidenceGraph_inj]
  ext
  simp [Relation.Map]

/-- Exchanging the rows and the columns of a board exchanges the two sides of its graph. -/
@[simp]
theorem boardGraph_map_prodComm (B : Finset (α × β)) :
    (B.map (Equiv.prodComm α β).toEmbedding).boardGraph = B.boardGraph.map Sum.swap := by
  rw [boardGraph_def, boardGraph_def, ← incidenceGraph_flip, incidenceGraph_inj]
  ext
  simp [flip]

/-! ### Rook numbers and matchings -/

/-- A set `C` of cells is nonattacking if and only if the corresponding edges cover `2 #C` vertices,
that is, `#C` rows and `#C` columns. -/
private theorem card_biUnion_edges_eq_iff [DecidableEq α] [DecidableEq β] {C : Finset (α × β)} :
    #(C.biUnion fun c ↦ (s(.inl c.1, .inr c.2) : Sym2 (α ⊕ β)).toFinset) = 2 * #C ↔
      C.IsNonattacking := by
  have hC : (C.biUnion fun c ↦ (s(.inl c.1, .inr c.2) : Sym2 (α ⊕ β)).toFinset) =
      (C.image Prod.fst).disjSum (C.image Prod.snd) := by
    ext (a | b) <;> simp [Sym2.toFinset_mk_eq]
  have hfst : #(C.image Prod.fst) ≤ #C := card_image_le
  have hsnd : #(C.image Prod.snd) ≤ #C := card_image_le
  rw [hC, card_disjSum, isNonattacking_def, ← card_image_iff, ← card_image_iff]
  omega

/-- **Rook numbers are matching numbers**: the number of ways to place `k` nonattacking rooks on a
board is the number of matchings with `k` edges of its bipartite graph. -/
theorem rookNumber_eq_matchingCount (B : Finset (α × β)) (k : ℕ) :
    B.rookNumber k = B.boardGraph.matchingCount k := by
  classical
  -- The edge of the graph given by a cell determines the cell.
  obtain ⟨e, he⟩ : ∃ e : α × β ↪ Sym2 (α ⊕ β), ∀ c, e c = s(.inl c.1, .inr c.2) :=
    ⟨⟨fun c ↦ s(.inl c.1, .inr c.2), fun c d h ↦ by simpa [Prod.ext_iff] using h⟩, fun _ ↦ rfl⟩
  have hB : B.boardGraph.edgeSet = B.map e := by
    simp only [edgeSet_boardGraph, coe_map, he]
  let : Fintype B.boardGraph.edgeSet := (hB ▸ (B.map e).finite_toSet).fintype
  have hB' : B.boardGraph.edgeFinset = B.map e := by
    rw [← coe_inj, coe_edgeFinset, hB]
  rw [rookNumber_eq_card_filter, matchingCount_eq_card_filter_powersetCard, hB', powersetCard_map,
    filter_map, card_map]
  refine congrArg card (filter_congr fun C hC ↦ ?_)
  simp [← (mem_powersetCard.1 hC).2, ← card_biUnion_edges_eq_iff, map_eq_image, image_biUnion, he]

end Finset
