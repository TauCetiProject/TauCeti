/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Chain
public import TauCeti.Combinatorics.GridPath.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# The nodes of a grid path

The nodes of a monotone grid path from `(a₀, b₀)` to `(a, b)` (`TauCeti.GridPath`) are its start
node together with the node reached by each step (`TauCeti.GridPath.nodes`). Along a path the first
index does not fall and the second does not grow, so any two nodes of a path are comparable for the
*path order*, in which `n` precedes `n'` when `n.1 ≤ n'.1` and `n'.2 ≤ n.2`
(`TauCeti.GridPath.isChain_nodes`). Conversely, every finite chain for the path order lying in the
rectangle between `(a₀, b₀)` and `(a, b)` is visited by some path
(`TauCeti.GridPath.exists_subset_nodes`): such a chain is a sequence of nodes ordered along the path
order, and consecutive nodes can be joined by steps.

Maximizing a nonnegative weight over the nodes of a path therefore amounts to maximizing it over
such chains. This is how the weighted inclusion chains of a multisegment at an adjacent cut are
computed by grid paths.

## Main declarations

* `TauCeti.GridPath.nodes`: the nodes visited by a path.
* `TauCeti.GridPath.card_nodes`: a path visits one more node than it has steps.
* `TauCeti.GridPath.nonempty_iff`: there is a path between two nodes exactly when they are in the
  path order.
* `TauCeti.GridPath.isChain_nodes`: the nodes of a path form a chain for the path order.
* `TauCeti.GridPath.exists_subset_nodes`: every finite chain for the path order between the two
  end nodes lies on some path.
-/

public section

namespace TauCeti

namespace GridPath

variable {a₀ b₀ a b a' b' : ℕ}

/-- The nodes visited by a path: its start node and the node reached by each of its steps. -/
def nodes : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (ℕ × ℕ)
  | _, _, nil => {(a₀, b₀)}
  | a, b, down p => insert (a, b) p.nodes
  | _, _, @right _ _ a b p => insert (a + 1, b) p.nodes

/-- The path without steps visits only its start node. -/
@[simp]
theorem nodes_nil : (nil : GridPath a₀ b₀ a₀ b₀).nodes = {(a₀, b₀)} := by
  simp [nodes]

/-- A step down to `(a, b)` adds the node `(a, b)`. -/
@[simp]
theorem nodes_down (p : GridPath a₀ b₀ a (b + 1)) : p.down.nodes = insert (a, b) p.nodes := by
  simp [nodes]

/-- A step right to `(a + 1, b)` adds the node `(a + 1, b)`. -/
@[simp]
theorem nodes_right (p : GridPath a₀ b₀ a b) : p.right.nodes = insert (a + 1, b) p.nodes := by
  simp [nodes]

/-- A path visits its start node. -/
@[simp]
theorem start_mem_nodes (p : GridPath a₀ b₀ a b) : (a₀, b₀) ∈ p.nodes := by
  induction p <;> simp [*]

/-- A path visits its end node. -/
@[simp]
theorem end_mem_nodes (p : GridPath a₀ b₀ a b) : (a, b) ∈ p.nodes := by
  cases p <;> simp

/-- The nodes of `p` followed by `q` are those of `p` and those of `q`. -/
@[simp]
theorem nodes_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).nodes = p.nodes ∪ q.nodes := by
  induction q with
  | nil => simp
  | down q ih => simp [ih]
  | right q ih => simp [ih]

/-- Every node of a path from `(a₀, b₀)` to `(a, b)` lies in the rectangle between these two
nodes. -/
@[grind →]
theorem bounds_of_mem_nodes {p : GridPath a₀ b₀ a b} {n : ℕ × ℕ} (hn : n ∈ p.nodes) :
    a₀ ≤ n.1 ∧ n.1 ≤ a ∧ b ≤ n.2 ∧ n.2 ≤ b₀ := by
  induction p with
  | nil => simp_all
  | down p ih =>
    have := p.le_and_le
    simp only [nodes_down, Finset.mem_insert] at hn
    rcases hn with rfl | hn
    · simp only
      omega
    · have := ih hn
      omega
  | right p ih =>
    have := p.le_and_le
    simp only [nodes_right, Finset.mem_insert] at hn
    rcases hn with rfl | hn
    · simp only
      omega
    · have := ih hn
      omega

/-- There is a path from `(a₀, b₀)` to `(a, b)` whenever `a₀ ≤ a` and `b ≤ b₀`. -/
theorem nonempty_of_le (ha : a₀ ≤ a) (hb : b ≤ b₀) : Nonempty (GridPath a₀ b₀ a b) := by
  induction a, ha using Nat.le_induction with
  | base =>
    induction hb using Nat.decreasingInduction with
    | self => exact ⟨nil⟩
    | of_succ b _ ih => exact ⟨ih.some.down⟩
  | succ a _ ih => exact ⟨ih.some.right⟩

/-- There is a path from `(a₀, b₀)` to `(a, b)` exactly when `a₀ ≤ a` and `b ≤ b₀`. -/
theorem nonempty_iff : Nonempty (GridPath a₀ b₀ a b) ↔ a₀ ≤ a ∧ b ≤ b₀ :=
  ⟨fun ⟨p⟩ ↦ p.le_and_le, fun h ↦ nonempty_of_le h.1 h.2⟩

/-- A path visits one more node than it has steps: every step reaches a new node. -/
theorem card_nodes (p : GridPath a₀ b₀ a b) : p.nodes.card + a₀ + b = a + b₀ + 1 := by
  induction p with
  | nil => simp; omega
  | down p ih | right p ih =>
    simp only [nodes_down, nodes_right]
    rw [Finset.card_insert_of_notMem]
    · omega
    · intro h
      have := bounds_of_mem_nodes h
      dsimp at this
      omega

/-- The nodes of a path form a chain for the path order, in which `n` precedes `n'` when
`n.1 ≤ n'.1` and `n'.2 ≤ n.2`. -/
theorem isChain_nodes (p : GridPath a₀ b₀ a b) :
    IsChain (fun n n' : ℕ × ℕ ↦ n.1 ≤ n'.1 ∧ n'.2 ≤ n.2) (p.nodes : Set (ℕ × ℕ)) := by
  induction p with
  | nil => simp
  | down p ih =>
    rw [nodes_down, Finset.coe_insert]
    refine ih.insert fun n hn _ ↦ .inr ?_
    have := bounds_of_mem_nodes (Finset.mem_coe.1 hn)
    simp only
    omega
  | right p ih =>
    rw [nodes_right, Finset.coe_insert]
    refine ih.insert fun n hn _ ↦ .inr ?_
    have := bounds_of_mem_nodes (Finset.mem_coe.1 hn)
    simp only
    omega

/-- Every finite chain of nodes for the path order (`n` precedes `n'` when `n.1 ≤ n'.1` and
`n'.2 ≤ n.2`) lying in the rectangle between `(a₀, b₀)` and `(a, b)` is visited by some path from
`(a₀, b₀)` to `(a, b)`. -/
theorem exists_subset_nodes {s : Finset (ℕ × ℕ)}
    (hs : IsChain (fun n n' : ℕ × ℕ ↦ n.1 ≤ n'.1 ∧ n'.2 ≤ n.2) (s : Set (ℕ × ℕ)))
    (hbounds : ∀ n ∈ s, a₀ ≤ n.1 ∧ n.1 ≤ a ∧ b ≤ n.2 ∧ n.2 ≤ b₀) (ha : a₀ ≤ a) (hb : b ≤ b₀) :
    ∃ p : GridPath a₀ b₀ a b, s ⊆ p.nodes := by
  classical
  induction s using Finset.induction_on_max_value (fun n : ℕ × ℕ ↦ (n.1 : ℤ) - n.2)
    generalizing a b with
  | empty => exact ⟨(nonempty_of_le ha hb).some, Finset.empty_subset _⟩
  | insert c s hc hmax ih =>
    -- The node `c` comes last in the path order among the nodes of `insert c s`: join a path
    -- through `s` ending at `c` to a path from `c` to `(a, b)`.
    rw [Finset.coe_insert] at hs
    have hc_bounds := hbounds c (Finset.mem_insert_self c s)
    have hle : ∀ n ∈ s, n.1 ≤ c.1 ∧ c.2 ≤ n.2 := by
      intro n hn
      have hfn := hmax n hn
      rcases hs (Set.mem_insert_of_mem c (Finset.mem_coe.2 hn)) (Set.mem_insert c _)
        (by rintro rfl; exact hc hn) with h | h
      · exact h
      · omega
    obtain ⟨q, hq⟩ := ih (hs.mono (Set.subset_insert c _))
      (fun n hn ↦ ⟨(hbounds n (Finset.mem_insert_of_mem hn)).1, (hle n hn).1, (hle n hn).2,
        (hbounds n (Finset.mem_insert_of_mem hn)).2.2.2⟩) hc_bounds.1 hc_bounds.2.2.2
    obtain ⟨r⟩ := nonempty_of_le (a₀ := c.1) (b₀ := c.2) hc_bounds.2.1 hc_bounds.2.2.1
    refine ⟨q.append r, ?_⟩
    rw [nodes_append, Finset.insert_subset_iff]
    exact ⟨Finset.mem_union_left _ (end_mem_nodes q), hq.trans Finset.subset_union_left⟩

end GridPath

end TauCeti
