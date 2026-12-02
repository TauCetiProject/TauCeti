/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.Basic
import Mathlib.Data.Finset.Card

/-!
# Vertices of monotone grid paths

The vertices of a grid path form a finite set, including both endpoints. Concatenation takes
unions of vertex sets. The coordinate bounds distinguish the new endpoint from all preceding
vertices, so every unit step adds exactly one vertex. These facts allow weights on grid nodes
to be summed along a path without counting any node twice.
-/

public section

namespace TauCeti.GridPath

variable {a₀ b₀ a b a' b' : ℕ}

/-- The finite set of vertices visited by a path, including both endpoints. -/
def vertices : {a b : ℕ} → GridPath a₀ b₀ a b → Finset (ℕ × ℕ)
  | _, _, .nil => {(a₀, b₀)}
  | a, b, .down p => insert (a, b) p.vertices
  | _, _, @GridPath.right _ _ a b p => insert (a + 1, b) p.vertices

@[simp]
theorem vertices_nil : (nil : GridPath a₀ b₀ a₀ b₀).vertices = {(a₀, b₀)} := (rfl)

@[simp]
theorem vertices_down (p : GridPath a₀ b₀ a (b + 1)) :
    p.down.vertices = insert (a, b) p.vertices := (rfl)

@[simp]
theorem vertices_right (p : GridPath a₀ b₀ a b) :
    p.right.vertices = insert (a + 1, b) p.vertices := (rfl)

/-- The endpoint of a path is visited. -/
@[simp]
theorem end_mem_vertices (p : GridPath a₀ b₀ a b) : (a, b) ∈ p.vertices := by
  cases p <;> simp

/-- The starting point of a path is visited. -/
@[simp]
theorem start_mem_vertices (p : GridPath a₀ b₀ a b) : (a₀, b₀) ∈ p.vertices := by
  induction p <;> simp_all

/-- Every visited node lies between the endpoints in both coordinates. -/
theorem bounds_of_mem_vertices (p : GridPath a₀ b₀ a b) {v : ℕ × ℕ}
    (hv : v ∈ p.vertices) : a₀ ≤ v.1 ∧ v.1 ≤ a ∧ b ≤ v.2 ∧ v.2 ≤ b₀ := by
  induction p with
  | nil => simp_all
  | down p ih =>
    simp only [vertices_down, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · have := p.le_and_le; dsimp; omega
    · have := ih hv; omega
  | right p ih =>
    simp only [vertices_right, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · have := p.le_and_le; dsimp; omega
    · have := ih hv; omega

/-- Two vertices are ordered along the path: their first coordinates increase while their
second coordinates decrease. -/
theorem comparable_of_mem_vertices (p : GridPath a₀ b₀ a b) {v w : ℕ × ℕ}
    (hv : v ∈ p.vertices) (hw : w ∈ p.vertices) :
    (v.1 ≤ w.1 ∧ w.2 ≤ v.2) ∨ (w.1 ≤ v.1 ∧ v.2 ≤ w.2) := by
  induction p with
  | nil => simp_all
  | down p ih =>
    simp only [vertices_down, Finset.mem_insert] at hv hw
    rcases hv with rfl | hv <;> rcases hw with rfl | hw
    · exact .inl ⟨le_rfl, le_rfl⟩
    · have := p.bounds_of_mem_vertices hw; exact .inr ⟨by omega, by omega⟩
    · have := p.bounds_of_mem_vertices hv; exact .inl ⟨by omega, by omega⟩
    · exact ih hv hw
  | right p ih =>
    simp only [vertices_right, Finset.mem_insert] at hv hw
    rcases hv with rfl | hv <;> rcases hw with rfl | hw
    · exact .inl ⟨le_rfl, le_rfl⟩
    · have := p.bounds_of_mem_vertices hw; exact .inr ⟨by omega, by omega⟩
    · have := p.bounds_of_mem_vertices hv; exact .inl ⟨by omega, by omega⟩
    · exact ih hv hw

/-- Concatenation visits precisely the vertices of its two constituent paths. -/
@[simp]
theorem vertices_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).vertices = p.vertices ∪ q.vertices := by
  induction q with
  | nil => simp
  | down q ih => simp [ih, Finset.union_insert]
  | right q ih => simp [ih, Finset.union_insert]

/-- The number of vertices is one more than the total number of unit steps. -/
theorem card_vertices (p : GridPath a₀ b₀ a b) :
    p.vertices.card + a₀ + b = a + b₀ + 1 := by
  induction p with
  | nil => simp; omega
  | @down a b p ih =>
    have hn : (a, b) ∉ p.vertices := by
      intro h; have := p.bounds_of_mem_vertices h; dsimp at this; omega
    rw [vertices_down, Finset.card_insert_of_notMem hn]
    omega
  | @right a b p ih =>
    have hn : (a + 1, b) ∉ p.vertices := by
      intro h; have := p.bounds_of_mem_vertices h; dsimp at this; omega
    rw [vertices_right, Finset.card_insert_of_notMem hn]
    omega

/-- Increasing the first coordinate and decreasing the second can always be done by unit
steps, including when either coordinate stays fixed. -/
theorem nonempty_of_le (ha : a₀ ≤ a) (hb : b ≤ b₀) : Nonempty (GridPath a₀ b₀ a b) := by
  have hrow : ∀ a, a₀ ≤ a → Nonempty (GridPath a₀ b₀ a b₀) := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact ⟨.nil⟩
    | succ a _ha ih => exact ih.map GridPath.right
  induction hb using Nat.decreasingInduction with
  | self => exact hrow a ha
  | of_succ b _hb ih => exact ih.map GridPath.down

/-- A path exists exactly when its endpoints have the required coordinate order. -/
theorem nonempty_iff : Nonempty (GridPath a₀ b₀ a b) ↔ a₀ ≤ a ∧ b ≤ b₀ :=
  ⟨fun ⟨p⟩ => p.le_and_le, fun h => nonempty_of_le h.1 h.2⟩

end TauCeti.GridPath
