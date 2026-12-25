/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int

/-!
# The large capacity for vertex Menger

Assigning each arrow capacity one more than the total vertex capacity makes a mixed separator
cheaper than this bound exactly when it contains no arrows. Both the mixed max-flow proof and
the split-network reduction use this criterion.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4 and the proof of Theorem 7.3.1.
-/

public section

namespace TauCeti

open Finset

variable {V : Type*} [Fintype V]

/-- The large capacity in the vertex Menger reduction. -/
def vertexMengerBound (c : V → ℕ) : ℤ := (∑ v, (c v : ℤ)) + 1

theorem vertexMengerBound_def (c : V → ℕ) :
    vertexMengerBound c = (∑ v, (c v : ℤ)) + 1 := (rfl)

/-- Every set of vertices weighs strictly less than the large capacity. -/
theorem sum_lt_vertexMengerBound (c : V → ℕ) (X : Finset V) :
    ∑ v ∈ X, (c v : ℤ) < vertexMengerBound c := by
  rw [vertexMengerBound_def, Int.lt_add_one_iff]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Int.natCast_nonneg _

theorem vertexMengerBound_pos (c : V → ℕ) : 0 < vertexMengerBound c := by
  simpa using sum_lt_vertexMengerBound c ∅

/-- The mixed weight is below the large capacity exactly when no arrows are selected.
This applies even before checking that the selected vertices and arrows separate the terminals. -/
theorem sum_add_sum_lt_vertexMengerBound_iff {α : Type*} (c : V → ℕ) (X : Finset V)
    (F : Finset α) :
    (∑ v ∈ X, (c v : ℤ)) + (∑ _ ∈ F, vertexMengerBound c) < vertexMengerBound c ↔ F = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun a ha ↦ h.not_ge ?_
    exact (single_le_sum (f := fun _ ↦ vertexMengerBound c)
      (fun _ _ ↦ (vertexMengerBound_pos c).le) ha).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ Int.natCast_nonneg _))
  · rintro rfl
    simpa using sum_lt_vertexMengerBound c X

end TauCeti
