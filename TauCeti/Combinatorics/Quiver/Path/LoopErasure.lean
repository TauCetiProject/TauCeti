/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.OrderDual
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Removing nonpositive loops from weighted quiver paths

If every closed path has nonpositive additive weight, a path can be replaced by one with
no repeated vertices and at least its original weight. On a finite quiver this bounds the
replacement's length strictly below the number of vertices. For a positive-length path, keeping
its final arrow gives a positive-length replacement of length at most the number of vertices.
This last form accommodates closed paths and supplies finite maxima of positive-length walk
weights in max-plus algebra. The underlying loop-erasure theorem for nonnegative closed paths
is stated without finiteness assumptions and gives a replacement of no greater weight.
-/

public section

namespace Quiver.Path

variable {V R : Type*} [Quiver V]

variable [AddMonoid R] [Preorder R] [AddLeftMono R] [AddRightMono R]

/-- If closed paths at the vertices of a path have nonnegative weight, there is a path with
no repeated vertices, the same endpoints, and no greater weight. -/
theorem exists_nodup_addWeight_le (w : ∀ {i j : V}, (i ⟶ j) → R)
    {a b : V} (p : Path a b)
    (hc : ∀ v ∈ p.vertices, ∀ c : Path v v, 0 ≤ c.addWeight w) :
    ∃ q : Path a b, q.vertices.Nodup ∧ q.addWeight w ≤ p.addWeight w := by
  induction p with
  | nil => exact ⟨nil, by simp, le_rfl⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hle⟩ := ih fun v hv ↦ hc v ((mem_vertices_cons p e).2 (Or.inl hv))
    by_cases hy : y ∈ p'.vertices
    · obtain ⟨p₁, p₂, rfl⟩ := p'.exists_eq_comp_of_mem_vertices hy
      have hnodup : p₁.vertices.Nodup := by
        rw [vertices_comp] at hp'
        rw [← p₁.dropLast_append_end_eq]
        exact hp'.sublist ((List.singleton_sublist.2 p₂.start_mem_vertices).append_left _)
      refine ⟨p₁, hnodup, ?_⟩
      have h0 := hc y (end_mem_vertices (p.cons e)) (p₂.cons e)
      simp only [addWeight_comp, addWeight_cons] at hle h0 ⊢
      calc p₁.addWeight w ≤ p₁.addWeight w + (p₂.addWeight w + w e) :=
            le_add_of_nonneg_right h0
        _ = p₁.addWeight w + p₂.addWeight w + w e := (add_assoc _ _ _).symm
        _ ≤ p.addWeight w + w e := add_le_add_left hle _
    · exact ⟨p'.cons e, by simpa only [vertices_cons] using hp'.concat hy,
        by simpa only [addWeight_cons] using add_le_add_left hle (w e)⟩

/-- On a finite quiver, nonpositive closed paths allow every path to be shortened to fewer
arrows than there are vertices, without decreasing its weight. -/
theorem exists_length_lt_card_addWeight_ge [Fintype V]
    (w : ∀ {i j : V}, (i ⟶ j) → R)
    (hw : ∀ (i : V) (p : Path i i), p.addWeight w ≤ 0)
    {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.length < Fintype.card V ∧ p.addWeight w ≤ q.addWeight w := by
  obtain ⟨q, hq, hpq⟩ := p.exists_nodup_addWeight_le
    (R := Rᵒᵈ) (fun {_ _} e ↦ OrderDual.toDual (w e)) (fun v _ c ↦ hw v c)
  exact ⟨q, by have := hq.length_le_card; simpa [Nat.lt_iff_add_one_le] using this, hpq⟩

/-- A path with at least one arrow admits a positive-length replacement of at most the number
of vertices and at least its weight, when every closed path has nonpositive weight. -/
theorem exists_pos_length_le_card_addWeight_ge [Fintype V]
    (w : ∀ {i j : V}, (i ⟶ j) → R)
    (hw : ∀ (i : V) (p : Path i i), p.addWeight w ≤ 0)
    {a b : V} (p : Path a b) (hp : 0 < p.length) :
    ∃ q : Path a b, 0 < q.length ∧ q.length ≤ Fintype.card V ∧
      p.addWeight w ≤ q.addWeight w := by
  cases p with
  | nil => simp at hp
  | cons p e =>
    obtain ⟨q, hq, hpq⟩ := p.exists_length_lt_card_addWeight_ge w hw
    exact ⟨q.cons e, by simp, by simpa [Nat.lt_iff_add_one_le] using hq,
      by simpa using add_le_add hpq le_rfl⟩

/-- On a finite quiver, a positive-length path can be replaced by a positive-length path with
the same endpoints and at most as many arrows as there are vertices. -/
theorem exists_pos_length_le_card [Fintype V] {a b : V} (p : Path a b) (hp : 0 < p.length) :
    ∃ q : Path a b, 0 < q.length ∧ q.length ≤ Fintype.card V := by
  obtain ⟨q, hq, hqn, -⟩ := p.exists_pos_length_le_card_addWeight_ge (R := ℕ) (fun _ ↦ 0)
    (fun _ c ↦ by rw [addWeight_const, nsmul_zero]) hp
  exact ⟨q, hq, hqn⟩

end Quiver.Path
