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

A path through two grids (`TauCeti.TwoGridPath`) has the edges of its two halves, each tagged by
its grid (`TauCeti.TwoGridPath.edges`); there are `2 * m` of them, whatever the diagonal node
(`TauCeti.TwoGridPath.card_edges`). Replacing a corner of a half, as a turn does, exchanges two
edges for two others (`TauCeti.GridPath.edges_down_right_append`,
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
* `TauCeti.TwoGridPath.edges`, `TauCeti.TwoGridPath.mem_edges`, `TauCeti.TwoGridPath.card_edges`,
  `TauCeti.TwoGridPath.edges_first`, `TauCeti.TwoGridPath.edges_last`.
* `TauCeti.TwoGridPath.edges_update`, `TauCeti.TwoGridPath.edges_of_half_eq_down_right_append`,
  `TauCeti.TwoGridPath.edges_update_right_down_append`, `TauCeti.TwoGridPath.edges_mk_down`,
  `TauCeti.TwoGridPath.edges_mk_right`: the edges before and after a turn.
* `TauCeti.TwoGridPath.IsVerticalEdge`, `TauCeti.TwoGridPath.pairNodeEdges`,
  `TauCeti.TwoGridPath.nodeEdges`: verticality and node-pair edge sets for two-grid paths, counted
  by `TauCeti.TwoGridPath.card_pairNodeEdges` and `TauCeti.TwoGridPath.card_nodeEdges`, with the
  node-pair edges before and after a diagonal turn in `TauCeti.TwoGridPath.nodeEdges_mk_down` and
  `TauCeti.TwoGridPath.nodeEdges_mk_right`.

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
  `New.Data.edges_rightPath`). Here an edge is a pair of nodes of `ℕ × ℕ`,
  and only the edges of a path through two grids carry the grid as a tag.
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

variable {m : ℕ}

/-- The edges of a path through the two grids: the edges of each half `Γ.half z`, tagged by the
grid `z` of that half. -/
def edges (Γ : TwoGridPath m) : Finset (Bool × (ℕ × ℕ) × (ℕ × ℕ)) :=
  {false} ×ˢ (Γ.half false).edges ∪ {true} ×ˢ (Γ.half true).edges

/-- An edge tagged by the grid `z` is an edge of the path through the two grids exactly when it is
an edge of its half in that grid. -/
@[simp]
theorem mem_edges {Γ : TwoGridPath m} {z : Bool} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    (z, e) ∈ Γ.edges ↔ e ∈ (Γ.half z).edges := by
  cases z <;> simp [edges]

/-- Each half of a path through the two grids has `m` edges, whatever its diagonal node, so the
path has `2 * m` edges. -/
theorem card_edges (Γ : TwoGridPath m) : #Γ.edges = 2 * m := by
  have h_half (z : Bool) : #(Γ.half z).edges = m := by
    have h_card := (Γ.half z).card_edges
    omega
  rw [edges, card_union_of_disjoint (disjoint_product.2 (.inl (by simp))), card_product,
    card_product, h_half, h_half]
  simp only [card_singleton]
  omega

/-- The first path, through `(0, 0)`, has in each grid the edges `((0, k), (0, k + 1))` of the
first column, `k < m`. -/
@[simp]
theorem edges_first :
    (first m).edges = univ ×ˢ (range m).image fun k ↦ ((0, k), (0, k + 1)) := by
  ext ⟨z, e⟩
  simp

/-- The last path, through `(m, m)`, has in each grid the edges `((k, m), (k + 1, m))` of the row
`m`, `k < m`. -/
@[simp]
theorem edges_last :
    (last m).edges = univ ×ˢ (range m).image fun k ↦ ((k, m), (k + 1, m)) := by
  ext ⟨z, e⟩
  simp

/-- The edges of a path through the two grids are those of its half in the grid `z` and those of
its half in the other grid `!z`, each tagged by its grid. -/
theorem edges_eq_union (Γ : TwoGridPath m) (z : Bool) :
    Γ.edges = {z} ×ˢ (Γ.half z).edges ∪ {!z} ×ˢ (Γ.half !z).edges := by
  ext ⟨z', e⟩
  cases z <;> cases z' <;> simp

/-- Replacing the half in the grid `z` by `p` replaces the edges tagged by `z` by those of `p`. -/
@[simp]
theorem edges_update (Γ : TwoGridPath m) (z : Bool)
    (p : GridPath 0 m Γ.diagonalIndex Γ.diagonalIndex) :
    (⟨Γ.diagonalIndex, Function.update Γ.half z p⟩ : TwoGridPath m).edges =
      {z} ×ˢ p.edges ∪ {!z} ×ˢ (Γ.half !z).edges := by
  rw [edges_eq_union _ z]
  simp

/-- Let the half in the grid `z` of `Γ` follow `q` to `(a, b + 1)`, step down to `(a, b)`, step
right to `(a + 1, b)` and follow `r`. The edges of `Γ` are the two sides `((a, b), (a + 1, b))` and
`((a, b), (a, b + 1))` of the square at `(a, b)` in the grid `z`, the edges of `q` and `r` in that
grid, and the edges of the other half. -/
theorem edges_of_half_eq_down_right_append {Γ : TwoGridPath m} {z : Bool} {a b : ℕ}
    {q : GridPath 0 m a (b + 1)} {r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex}
    (hΓ : Γ.half z = q.down.right.append r) :
    Γ.edges = insert (z, (a, b), (a + 1, b)) (insert (z, (a, b), (a, b + 1))
      ({z} ×ˢ (q.edges ∪ r.edges) ∪ {!z} ×ˢ (Γ.half !z).edges)) := by
  rw [edges_eq_union Γ z, hΓ, GridPath.edges_down_right_append]
  ext ⟨z', e⟩
  simp only [mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq]
  tauto

/-- Let the half in the grid `z` of `Γ` be replaced by the path that follows `q` to `(a, b + 1)`,
steps right to `(a + 1, b + 1)`, steps down to `(a + 1, b)` and follows `r`. The edges of the new
path are the two sides `((a + 1, b), (a + 1, b + 1))` and `((a, b + 1), (a + 1, b + 1))` of the
square at `(a, b)` in the grid `z`, the edges of `q` and `r` in that grid, and the edges of the
other half of `Γ`. -/
theorem edges_update_right_down_append (Γ : TwoGridPath m) (z : Bool) {a b : ℕ}
    (q : GridPath 0 m a (b + 1)) (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex) :
    (⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ :
        TwoGridPath m).edges =
      insert (z, (a + 1, b), (a + 1, b + 1)) (insert (z, (a, b + 1), (a + 1, b + 1))
        ({z} ×ˢ (q.edges ∪ r.edges) ∪ {!z} ×ˢ (Γ.half !z).edges)) := by
  rw [edges_update, GridPath.edges_right_down_append]
  ext ⟨z', e⟩
  simp only [mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq]
  tauto

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step down to `(j, j)`, the edges
are the last edges `((j, j), (j, j + 1))` in both grids and the edges of the `q z`. -/
@[simp]
theorem edges_mk_down {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j, fun z ↦ (q z).down⟩ : TwoGridPath m).edges =
      univ ×ˢ {((j, j), (j, j + 1))} ∪ univ.biUnion fun z ↦ {z} ×ˢ (q z).edges := by
  ext ⟨z, e⟩
  cases z <;> simp

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step right to `(j + 1, j + 1)`,
the edges are the last edges `((j, j + 1), (j + 1, j + 1))` in both grids and the edges of the
`q z`. -/
@[simp]
theorem edges_mk_right {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j + 1, fun z ↦ (q z).right⟩ : TwoGridPath m).edges =
      univ ×ˢ {((j, j + 1), (j + 1, j + 1))} ∪ univ.biUnion fun z ↦ {z} ×ˢ (q z).edges := by
  ext ⟨z, e⟩
  cases z <;> simp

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

/-- The edges of a pair `q` of monotone paths, one in each grid, recorded as pairs of grid nodes
`((z, u), (z, v))`. -/
def pairNodeEdges {a₀ b₀ a b : ℕ} (q : Bool → GridPath a₀ b₀ a b) :
    Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  ((q false).edges.image fun e ↦ ((false, e.1), (false, e.2))) ∪
    ((q true).edges.image fun e ↦ ((true, e.1), (true, e.2)))

/-- Membership in `pairNodeEdges`. -/
@[simp]
theorem mem_pairNodeEdges {a₀ b₀ a b : ℕ} {q : Bool → GridPath a₀ b₀ a b}
    {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ pairNodeEdges q ↔ z = z' ∧ (u, v) ∈ (q z).edges := by
  cases z <;> cases z' <;> simp [pairNodeEdges]

/-- The node-pair edges of a pair of paths are counted grid by grid. -/
theorem card_pairNodeEdges {a₀ b₀ a b : ℕ} (q : Bool → GridPath a₀ b₀ a b) :
    #(pairNodeEdges q) = #(q false).edges + #(q true).edges := by
  have hinj (z : Bool) : Function.Injective
      fun e : (ℕ × ℕ) × (ℕ × ℕ) ↦ ((z, e.1), (z, e.2)) := fun e e' h ↦ by
    simpa [Prod.ext_iff] using h
  rw [pairNodeEdges, card_union_of_disjoint, card_image_of_injective _ (hinj false),
    card_image_of_injective _ (hinj true)]
  simp [disjoint_left]

/-- The edge set of a path through the two grids, with each edge recorded as a pair of grid nodes
`((z, u), (z, v))`: the edges `pairNodeEdges` of its two halves. -/
def nodeEdges (Γ : TwoGridPath m) : Finset ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) :=
  pairNodeEdges Γ.half

/-- Unfolding lemma for `nodeEdges`. -/
theorem nodeEdges_def (Γ : TwoGridPath m) : Γ.nodeEdges = pairNodeEdges Γ.half :=
  (rfl)

/-- Membership in `nodeEdges`. -/
@[simp]
theorem mem_nodeEdges {Γ : TwoGridPath m} {z z' : Bool} {u v : ℕ × ℕ} :
    ((z, u), (z', v)) ∈ Γ.nodeEdges ↔ z = z' ∧ (u, v) ∈ (Γ.half z).edges :=
  mem_pairNodeEdges

/-- A path through the two grids has `2 * m` node-pair edges, as many as `TwoGridPath.edges`. -/
theorem card_nodeEdges (Γ : TwoGridPath m) : #Γ.nodeEdges = 2 * m := by
  have h₀ := (Γ.half false).card_edges
  have h₁ := (Γ.half true).card_edges
  rw [nodeEdges_def, card_pairNodeEdges]
  omega

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step down to `(j, j)`, the
node-pair edges are the two last edges `((z, j, j), (z, j, j + 1))` and the edges
`TwoGridPath.pairNodeEdges q` of the `q z`. -/
theorem nodeEdges_mk_down {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j, fun z ↦ (q z).down⟩ : TwoGridPath m).nodeEdges =
      insert ((true, j, j), (true, j, j + 1))
        (insert ((false, j, j), (false, j, j + 1)) (pairNodeEdges q)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [nodeEdges_def, GridPath.edges_down]

/-- If both halves reach `(j, j + 1)` along `q z` and end with a step right to `(j + 1, j + 1)`,
the node-pair edges are the two last edges `((z, j, j + 1), (z, j + 1, j + 1))` and the edges
`TwoGridPath.pairNodeEdges q` of the `q z`. -/
theorem nodeEdges_mk_right {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
    (⟨j + 1, fun z ↦ (q z).right⟩ : TwoGridPath m).nodeEdges =
      insert ((true, j, j + 1), (true, j + 1, j + 1))
        (insert ((false, j, j + 1), (false, j + 1, j + 1)) (pairNodeEdges q)) := by
  ext ⟨⟨z, u⟩, ⟨z', v⟩⟩
  cases z <;> cases z' <;> simp [nodeEdges_def, GridPath.edges_right]

end TwoGridPath

end TauCeti
