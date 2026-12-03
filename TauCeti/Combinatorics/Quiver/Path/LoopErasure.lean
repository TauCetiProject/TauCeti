/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Fintype.Card

/-!
# Removing nonpositive loops from weighted quiver paths

If every closed path has nonpositive additive weight, a path can be replaced by one with
no repeated vertices and at least its original weight. On a finite quiver this bounds the
replacement's length strictly below the number of vertices. For a positive-length path, keeping
its final arrow gives a positive-length replacement of length at most the number of vertices.
This last form accommodates closed paths and supplies finite maxima of positive-length walk
weights in max-plus algebra.
-/

public section

namespace Quiver.Path

variable {V R : Type*} [Quiver V]

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Erasing loops of nonpositive weight gives a path with distinct vertices and no smaller
additive weight. -/
theorem exists_nodup_addWeight_ge (w : ∀ {i j : V}, (i ⟶ j) → R)
    (hw : ∀ (i : V) (p : Path i i), p.addWeight w ≤ 0)
    {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ p.addWeight w ≤ q.addWeight w := by
  classical
  induction p with
  | nil => exact ⟨nil, by simp, le_rfl⟩
  | @cons b c p e ih =>
    obtain ⟨q, hq, hpq⟩ := ih
    by_cases hc : c ∈ q.vertices
    · obtain ⟨q₁, q₂, rfl⟩ := q.exists_eq_comp_of_mem_vertices hc
      refine ⟨q₁, (q₁.vertices_prefix_comp q₂).nodup hq, ?_⟩
      calc
        (p.cons e).addWeight w ≤ ((q₁.comp q₂).cons e).addWeight w := by
          simpa using add_le_add hpq le_rfl
        _ = q₁.addWeight w + (q₂.cons e).addWeight w := by simp [add_assoc]
        _ ≤ q₁.addWeight w := add_le_of_nonpos_right (hw _ _)
    · exact ⟨q.cons e, (List.nodup_concat _ _).mpr ⟨hc, hq⟩,
        by simpa using add_le_add hpq le_rfl⟩

/-- On a finite quiver, nonpositive closed paths allow every path to be shortened to fewer
arrows than there are vertices, without decreasing its weight. -/
theorem exists_length_lt_card_addWeight_ge [Fintype V]
    (w : ∀ {i j : V}, (i ⟶ j) → R)
    (hw : ∀ (i : V) (p : Path i i), p.addWeight w ≤ 0)
    {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.length < Fintype.card V ∧ p.addWeight w ≤ q.addWeight w := by
  obtain ⟨q, hq, hpq⟩ := p.exists_nodup_addWeight_ge w hw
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

end Quiver.Path
