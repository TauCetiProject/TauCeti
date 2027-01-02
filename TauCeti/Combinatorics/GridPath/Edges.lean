/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Nodes
public import TauCeti.Combinatorics.GridPath.TwoGrid
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Nat

/-!
# The edges of grid paths

Each step of a monotone grid path (`TauCeti.GridPath`) crosses one edge of the grid `ℕ × ℕ`. An
edge is recorded as the pair of its two nodes, the one with the smaller indices first
(`TauCeti.GridPath.edges`): the step down from `(a, b + 1)` to `(a, b)` crosses the edge
`((a, b), (a, b + 1))`, and the step right from `(a, b)` to `(a + 1, b)` the edge
`((a, b), (a + 1, b))`. So every edge raises one index by one
(`TauCeti.GridPath.snd_eq_or_snd_eq_of_mem_edges`), both of its nodes are nodes of the path
(`TauCeti.GridPath.mem_nodes_of_mem_edges`), and a path from `(a₀, b₀)` to `(a, b)` has
`(a - a₀) + (b₀ - b)` edges, one fewer than its nodes (`TauCeti.GridPath.card_edges`,
`TauCeti.GridPath.card_nodes_eq_card_edges_add_one`).

A path through two grids (`TauCeti.TwoGridPath`) has the edges of its two halves, each recorded as
the pair of its nodes tagged by their grid (`TauCeti.TwoGridPath.edges`); there are `2 * m` of them,
whatever the diagonal node (`TauCeti.TwoGridPath.card_edges`). Replacing a corner of a half, as a
turn does, exchanges two edges for two others (`TauCeti.GridPath.edges_down_right_append`,
`TauCeti.GridPath.edges_right_down_append`). So a turn of a path through two grids
(`TauCeti.TwoGridPath.Turn`) changes two of its edges: off the diagonal, the two sides of the square
at the corner in one half (`TauCeti.TwoGridPath.edges_of_half_eq_down_right_append`,
`TauCeti.TwoGridPath.edges_update_right_down_append`), and on the diagonal, the last edge of each
half (`TauCeti.TwoGridPath.edges_mk_down`, `TauCeti.TwoGridPath.edges_mk_right`).

In the application a matrix is attached to each edge of a path, and the theta lift (or transposed
lift) along the edge is taken with that matrix as finite datum; the count of edges bounds the
number of such tuples of matrices.

## Main declarations

* `TauCeti.GridPath.edges`, `TauCeti.GridPath.edges_append`, `TauCeti.GridPath.card_edges`.
* `TauCeti.GridPath.edges_column`, `TauCeti.GridPath.edges_row`: the edges of the first column and
  of a row.
* `TauCeti.TwoGridPath.pairNodeEdges`, `TauCeti.TwoGridPath.card_pairNodeEdges`: the edges of a pair
  of paths, one in each grid, as pairs of grid nodes.
* `TauCeti.TwoGridPath.edges`, `TauCeti.TwoGridPath.mem_edges`, `TauCeti.TwoGridPath.card_edges`,
  `TauCeti.TwoGridPath.edges_first`, `TauCeti.TwoGridPath.edges_last`.
* `TauCeti.TwoGridPath.edges_update`, `TauCeti.TwoGridPath.edges_of_half_eq_down_right_append`,
  `TauCeti.TwoGridPath.edges_update_right_down_append`, `TauCeti.TwoGridPath.edges_mk_down`,
  `TauCeti.TwoGridPath.edges_mk_right`: the edges before and after a turn.
* `TauCeti.TwoGridPath.endpoints_ne_corner_of_mem_image_edges`: the edges that a turn keeps avoid
  the node it removes and the node it adds.
* `TauCeti.TwoGridPath.IsVerticalEdge`: verticality of an edge of the two grids.

## References

* Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `src/New/Determinant/AuxiliaryForms/PathData.lean` (`New.GridPath.edges`,
  `New.GridPath.edges_append`, `New.GridPath.eq_and_le_of_mem_edges`, `New.GridPath.card_edges`,
  `New.TwoGridPath.edges`, `New.TwoGridPath.card_edges`, `New.Data.IsVerticalEdge`), with the edge
  sets of corners from
  `src/New/Determinant/AuxiliaryForms/Turns.lean` (`New.Data.edges_eq_oldEdges_innerCorner`,
  `New.Data.edges_update_eq_newEdges_innerCorner`), and of diagonal turns from
  `src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean` (`New.Data.edges_downPath`,
  `New.Data.edges_rightPath`). Here an edge of a single path is a pair of
  nodes of `ℕ × ℕ`, and only the nodes of a path through two grids carry the grid as a tag.
-/

public section

namespace TauCeti

open Finset

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

/-- The edges crossed by the steps of a path, each recorded as the pair of its nodes with the node
of smaller indices first: the step down from `(a, b + 1)` to `(a, b)` crosses `((a, b), (a, b + 1))`
and the step right from `(a, b)` to `(a + 1, b)` crosses `((a, b), (a + 1, b))`. -/
def edges : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset ((ℕ × ℕ) × (ℕ × ℕ))
  | _, _, nil => ∅
  | a, b, down p => insert ((a, b), (a, b + 1)) p.edges
  | _, _, @right _ _ a b p => insert ((a, b), (a + 1, b)) p.edges

/-- The path without steps has no edges. -/
@[simp]
theorem edges_nil : (nil : GridPath a₀ b₀ a₀ b₀).edges = ∅ := by
  simp [edges]

/-- A step down from `(a, b + 1)` to `(a, b)` adds the edge `((a, b), (a, b + 1))`. -/
@[simp]
theorem edges_down (p : GridPath a₀ b₀ a (b + 1)) :
    p.down.edges = insert ((a, b), (a, b + 1)) p.edges := by
  simp [edges]

/-- A step right from `(a, b)` to `(a + 1, b)` adds the edge `((a, b), (a + 1, b))`. -/
@[simp]
theorem edges_right (p : GridPath a₀ b₀ a b) :
    p.right.edges = insert ((a, b), (a + 1, b)) p.edges := by
  simp [edges]

/-- The edges of `p` followed by `q` are those of `p` and those of `q`. -/
@[simp]
theorem edges_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).edges = p.edges ∪ q.edges := by
  induction q with
  | nil => simp
  | down q ih => simp [ih]
  | right q ih => simp [ih]

/-- Each edge of a path raises exactly one of the two indices by one. -/
@[grind →]
theorem snd_eq_or_snd_eq_of_mem_edges {p : GridPath a₀ b₀ a b} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ p.edges) : e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 + 1, e.1.2) := by
  induction p with
  | nil => simp at he
  | down p ih =>
    rw [edges_down, mem_insert] at he
    rcases he with rfl | he
    · exact .inl rfl
    · exact ih he
  | right p ih =>
    rw [edges_right, mem_insert] at he
    rcases he with rfl | he
    · exact .inr rfl
    · exact ih he

/-- Both nodes of an edge of a path are nodes of the path. -/
@[grind →]
theorem mem_nodes_of_mem_edges {p : GridPath a₀ b₀ a b} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ p.edges) : e.1 ∈ p.nodes ∧ e.2 ∈ p.nodes := by
  induction p with
  | nil => simp at he
  | down p ih =>
    rw [edges_down, mem_insert] at he
    rcases he with rfl | he
    · simp
    · simp only [nodes_down]
      exact (ih he).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·)
  | right p ih =>
    rw [edges_right, mem_insert] at he
    rcases he with rfl | he
    · simp
    · simp only [nodes_right]
      exact (ih he).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·)

/-- A path from `(a₀, b₀)` to `(a, b)` has `(a - a₀) + (b₀ - b)` edges, stated without
subtraction. -/
theorem card_edges (p : GridPath a₀ b₀ a b) : #p.edges + a₀ + b = a + b₀ := by
  induction p with
  | nil => simp
  | @down a b p ih =>
    -- The new edge starts at `(a, b)`, below every node of `p`.
    have h_new : ((a, b), (a, b + 1)) ∉ p.edges := fun he ↦ by
      have h_bounds := bounds_of_mem_nodes (mem_nodes_of_mem_edges he).1
      dsimp only at h_bounds
      omega
    rw [edges_down, card_insert_of_notMem h_new]
    omega
  | @right a b p ih =>
    -- The new edge ends at `(a + 1, b)`, to the right of every node of `p`.
    have h_new : ((a, b), (a + 1, b)) ∉ p.edges := fun he ↦ by
      have h_bounds := bounds_of_mem_nodes (mem_nodes_of_mem_edges he).2
      dsimp only at h_bounds
      omega
    rw [edges_right, card_insert_of_notMem h_new]
    omega

/-- A path visits one more node than it crosses edges. -/
theorem card_nodes_eq_card_edges_add_one (p : GridPath a₀ b₀ a b) :
    #p.nodes = #p.edges + 1 := by
  have h_nodes := p.card_nodes
  have h_edges := p.card_edges
  omega

/-- The path down the first column from `(0, m)` to `(0, b)` crosses the edges
`((0, k), (0, k + 1))` with `b ≤ k < m`. -/
@[simp]
theorem edges_column (hb : b ≤ m) :
    (column hb).edges = (Ico b m).image fun k ↦ ((0, k), (0, k + 1)) := by
  induction hb using Nat.decreasingInduction with
  | self => simp
  | of_succ b hb ih =>
    rw [column_of_lt hb, edges_down, ih, ← Finset.insert_Ico_add_one_left_eq_Ico hb, image_insert]

/-- The path along the row `m` from `(0, m)` to `(a, m)` crosses the edges `((k, m), (k + 1, m))`
with `k < a`. -/
@[simp]
theorem edges_row (m a : ℕ) : (row m a).edges = (range a).image fun k ↦ ((k, m), (k + 1, m)) := by
  induction a with
  | zero => simp
  | succ a ih => rw [row_succ, edges_right, ih, range_add_one, image_insert]

/-- Let a path follow `q` to `(i, j + 1)`, step down to `(i, j)`, step right to `(i + 1, j)` and
follow `r`. Its edges are those of `q` and `r` and the two sides `((i, j), (i, j + 1))` and
`((i, j), (i + 1, j))` of the square at `(i, j)`. -/
theorem edges_down_right_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) :
    (q.down.right.append r).edges =
      insert ((i, j), (i + 1, j)) (insert ((i, j), (i, j + 1)) (q.edges ∪ r.edges)) := by
  simp [insert_union]

/-- Let a path follow `q` to `(i, j + 1)`, step right to `(i + 1, j + 1)`, step down to
`(i + 1, j)` and follow `r`. Its edges are those of `q` and `r` and the two sides
`((i, j + 1), (i + 1, j + 1))` and `((i + 1, j), (i + 1, j + 1))` of the square at `(i, j)`. -/
theorem edges_right_down_append {i j : ℕ} (q : GridPath a₀ b₀ i (j + 1))
    (r : GridPath (i + 1) j a b) :
    (q.right.down.append r).edges =
      insert ((i + 1, j), (i + 1, j + 1))
        (insert ((i, j + 1), (i + 1, j + 1)) (q.edges ∪ r.edges)) := by
  simp [insert_union]

end GridPath

namespace TwoGridPath

variable {a₀ b₀ a b m : ℕ}

/-- The edges of a pair `q` of monotone paths, one in each grid, recorded as pairs of grid nodes
`((z, u), (z, v))`. -/
def pairNodeEdges (q : Bool → GridPath a₀ b₀ a b) :
    Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  (q false).edges.image (Prod.map (Prod.mk false) (Prod.mk false)) ∪
    (q true).edges.image (Prod.map (Prod.mk true) (Prod.mk true))

/-- Membership in `pairNodeEdges`. -/
@[simp]
theorem mem_pairNodeEdges {q : Bool → GridPath a₀ b₀ a b} {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ pairNodeEdges q ↔ z = z' ∧ (u, v) ∈ (q z).edges := by
  cases z <;> cases z' <;> simp [pairNodeEdges]

/-- The node-pair edges of a pair of paths are counted grid by grid. -/
theorem card_pairNodeEdges (q : Bool → GridPath a₀ b₀ a b) :
    #(pairNodeEdges q) = #(q false).edges + #(q true).edges := by
  have hinj (z : Bool) : Function.Injective
      (Prod.map (Prod.mk z) (Prod.mk z) : (ℕ × ℕ) × (ℕ × ℕ) → _) :=
    (Prod.mk_right_injective z).prodMap (Prod.mk_right_injective z)
  rw [pairNodeEdges, card_union_of_disjoint, card_image_of_injective _ (hinj false),
    card_image_of_injective _ (hinj true)]
  simp [disjoint_left]

/-- The edges of a path through the two grids: the edges of its two halves, each recorded as the
pair `((z, u), (z, v))` of its nodes in the grid `z` of its half. -/
def edges (Γ : TwoGridPath m) : Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  pairNodeEdges Γ.half

/-- The edges of a path through the two grids are those of its pair of halves. -/
theorem edges_def (Γ : TwoGridPath m) : Γ.edges = pairNodeEdges Γ.half :=
  (rfl)

/-- A pair of nodes is an edge of the path through the two grids exactly when both nodes lie in the
same grid and form an edge of the half in that grid. -/
@[simp]
theorem mem_edges {Γ : TwoGridPath m} {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ Γ.edges ↔ z = z' ∧ (u, v) ∈ (Γ.half z).edges :=
  mem_pairNodeEdges

/-- Each half of a path through the two grids has `m` edges, whatever its diagonal node, so the
path has `2 * m` edges. -/
theorem card_edges (Γ : TwoGridPath m) : #Γ.edges = 2 * m := by
  have h₀ := (Γ.half false).card_edges
  have h₁ := (Γ.half true).card_edges
  rw [edges_def, card_pairNodeEdges]
  omega

/-- The first path, through `(0, 0)`, has in each grid `z` the edges `((z, 0, k), (z, 0, k + 1))`
of the first column, `k < m`. -/
@[simp]
theorem edges_first :
    (first m).edges = (univ ×ˢ range m).image fun e ↦ ((e.1, 0, e.2), (e.1, 0, e.2 + 1)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp

/-- The last path, through `(m, m)`, has in each grid `z` the edges `((z, k, m), (z, k + 1, m))` of
the row `m`, `k < m`. -/
@[simp]
theorem edges_last :
    (last m).edges = (univ ×ˢ range m).image fun e ↦ ((e.1, e.2, m), (e.1, e.2 + 1, m)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp

/-- The edges of a path through the two grids are those of its half in the grid `z` and those of
its half in the other grid `!z`, with each node tagged by its grid. -/
theorem edges_eq_union (Γ : TwoGridPath m) (z : Bool) :
    Γ.edges = (Γ.half z).edges.image (Prod.map (Prod.mk z) (Prod.mk z)) ∪
      (Γ.half !z).edges.image (Prod.map (Prod.mk !z) (Prod.mk !z)) := by
  cases z
  · rfl
  · exact union_comm _ _

/-- Replacing the half in the grid `z` by `p` replaces the edges in the grid `z` by those of `p`. -/
@[simp]
theorem edges_update (Γ : TwoGridPath m) (z : Bool)
    (p : GridPath 0 m Γ.diagonalIndex Γ.diagonalIndex) :
    (⟨Γ.diagonalIndex, Function.update Γ.half z p⟩ : TwoGridPath m).edges =
      p.edges.image (Prod.map (Prod.mk z) (Prod.mk z)) ∪
        (Γ.half !z).edges.image (Prod.map (Prod.mk !z) (Prod.mk !z)) := by
  rw [edges_eq_union _ z]
  simp

/-- Let the half in the grid `z` of `Γ` follow `q` to `(a, b + 1)`, step down to `(a, b)`, step
right to `(a + 1, b)` and follow `r`. The edges of `Γ` are the two sides
`((z, a, b), (z, a + 1, b))` and `((z, a, b), (z, a, b + 1))` of the square at `(a, b)` in the grid
`z`, the edges of `q` and `r` in that grid, and the edges of the other half. -/
theorem edges_of_half_eq_down_right_append {Γ : TwoGridPath m} {z : Bool} {a b : ℕ}
    {q : GridPath 0 m a (b + 1)} {r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex}
    (hΓ : Γ.half z = q.down.right.append r) :
    Γ.edges = insert ((z, a, b), (z, a + 1, b)) (insert ((z, a, b), (z, a, b + 1))
      ((q.edges ∪ r.edges).image (Prod.map (Prod.mk z) (Prod.mk z)) ∪
        (Γ.half !z).edges.image (Prod.map (Prod.mk !z) (Prod.mk !z)))) := by
  rw [edges_eq_union Γ z, hΓ, GridPath.edges_down_right_append]
  simp only [image_insert, insert_union, Prod.map_apply]

/-- Let the half in the grid `z` of `Γ` be replaced by the path that follows `q` to `(a, b + 1)`,
steps right to `(a + 1, b + 1)`, steps down to `(a + 1, b)` and follows `r`. The edges of the new
path are the two sides `((z, a + 1, b), (z, a + 1, b + 1))` and
`((z, a, b + 1), (z, a + 1, b + 1))` of the square at `(a, b)` in the grid `z`, the edges of `q` and
`r` in that grid, and the edges of the other half of `Γ`. -/
theorem edges_update_right_down_append (Γ : TwoGridPath m) (z : Bool) {a b : ℕ}
    (q : GridPath 0 m a (b + 1)) (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex) :
    (⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ :
        TwoGridPath m).edges =
      insert ((z, a + 1, b), (z, a + 1, b + 1)) (insert ((z, a, b + 1), (z, a + 1, b + 1))
        ((q.edges ∪ r.edges).image (Prod.map (Prod.mk z) (Prod.mk z)) ∪
          (Γ.half !z).edges.image (Prod.map (Prod.mk !z) (Prod.mk !z)))) := by
  rw [edges_update, GridPath.edges_right_down_append]
  simp only [image_insert, insert_union, Prod.map_apply]

/-- Let `q` be a path to `(a, b + 1)` and `r` a path from `(a + 1, b)` in the grid `z`, and `p` a
path in the other grid `!z`. No edge of `q`, `r` or `p` has the node `(z, a, b)` or
`(z, a + 1, b + 1)` as an end: these are the nodes that a turn at the square `(a, b)` of the grid
`z` removes and adds. -/
theorem endpoints_ne_corner_of_mem_image_edges {z : Bool} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    {q : GridPath a₀ b₀ a (b + 1)} {r : GridPath (a + 1) b a₁ b₁} {p : GridPath a₂ b₂ a₃ b₃}
    {e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)}
    (he : e ∈ (q.edges ∪ r.edges).image (Prod.map (Prod.mk z) (Prod.mk z)) ∪
      p.edges.image (Prod.map (Prod.mk !z) (Prod.mk !z))) :
    (e.1 ≠ (z, a, b) ∧ e.1 ≠ (z, a + 1, b + 1)) ∧
      e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1) := by
  simp only [mem_union, mem_image] at he
  rcases he with ⟨⟨u, v⟩, h | h, rfl⟩ | ⟨⟨u, v⟩, -, rfl⟩
  iterate 2
    have hu := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges h).1
    have hv := GridPath.bounds_of_mem_nodes (GridPath.mem_nodes_of_mem_edges h).2
    grind
  simp

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step down to `(j, j)`, the edges
are the two last edges `((z, j, j), (z, j, j + 1))` and the edges `pairNodeEdges q` of the
`q z`. -/
@[simp]
theorem edges_mk_down {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j, fun z ↦ (q z).down⟩ : TwoGridPath m).edges =
      insert ((true, j, j), (true, j, j + 1))
        (insert ((false, j, j), (false, j, j + 1)) (pairNodeEdges q)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step right to `(j + 1, j + 1)`,
the edges are the two last edges `((z, j, j + 1), (z, j + 1, j + 1))` and the edges
`pairNodeEdges q` of the `q z`. -/
@[simp]
theorem edges_mk_right {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j + 1, fun z ↦ (q z).right⟩ : TwoGridPath m).edges =
      insert ((true, j, j + 1), (true, j + 1, j + 1))
        (insert ((false, j, j + 1), (false, j + 1, j + 1)) (pairNodeEdges q)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp

/-- An edge `(p, q)` of the two grids (with each node carrying its grid tag `Bool` and coordinates
`ℕ × ℕ`) is *vertical* when its first coordinate changes in the transposed enlarged grid
(`p.1 = true`) or stays fixed in the ordinary grid (`p.1 = false`). -/
def IsVerticalEdge (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) : Prop :=
  e.1.1 ↔ e.1.2.1 ≠ e.2.2.1

/-- Characterization of `IsVerticalEdge`. -/
@[simp]
theorem isVerticalEdge_iff (e : (Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :
    IsVerticalEdge e ↔ (e.1.1 ↔ e.1.2.1 ≠ e.2.2.1) :=
  Iff.rfl

end TwoGridPath

end TauCeti
