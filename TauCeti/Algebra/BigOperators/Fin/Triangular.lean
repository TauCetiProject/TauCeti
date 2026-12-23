/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Descending triangular recursion on finite tuples

This file defines backward substitution for a finite strictly upper-triangular recurrence. The
construction works over a non-unital, non-associative ring, is uniquely characterized by its
recursion equation, and commutes with non-unital ring homomorphisms.
-/

open scoped BigOperators

public noncomputable section

namespace Fin

/-- Backward substitution for a strictly upper-triangular recurrence on `Fin (d + 1)`. -/
def descendingTriangularSolution {A : Type*} [NonUnitalNonAssocRing A] {d : ℕ}
    (b : Fin (d + 1) → A) (m : Fin (d + 1) → Fin (d + 1) → A)
    (a : Fin (d + 1)) : A :=
  b a - ∑ x, if a < x then descendingTriangularSolution b m x * m x a else 0
termination_by d - (a : ℕ)
decreasing_by
  omega

/-- The defining equation for descending triangular backward substitution. -/
theorem descendingTriangularSolution_eq {A : Type*} [NonUnitalNonAssocRing A] {d : ℕ}
    (b : Fin (d + 1) → A) (m : Fin (d + 1) → Fin (d + 1) → A)
    (a : Fin (d + 1)) :
    descendingTriangularSolution b m a =
      b a - ∑ x, if a < x then descendingTriangularSolution b m x * m x a else 0 := by
  rw [descendingTriangularSolution]

/-- The descending triangular recursion has a unique solution. -/
theorem eq_descendingTriangularSolution {A : Type*} [NonUnitalNonAssocRing A] {d : ℕ}
    (b : Fin (d + 1) → A) (m : Fin (d + 1) → Fin (d + 1) → A)
    (q : Fin (d + 1) → A)
    (hq : ∀ a, q a = b a - ∑ x, if a < x then q x * m x a else 0) :
    q = descendingTriangularSolution b m := by
  funext a
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [hq, descendingTriangularSolution]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hax : a < x
      · simp only [hax, ↓reduceIte]
        rw [ih (d - (x : ℕ)) (by omega) x rfl]
      · simp only [hax, ↓reduceIte]

/-- Descending triangular backward substitution commutes with non-unital ring homomorphisms. -/
theorem map_descendingTriangularSolution {A B : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] {d : ℕ} (φ : A →ₙ+* B) (b : Fin (d + 1) → A)
    (m : Fin (d + 1) → Fin (d + 1) → A) : ∀ a,
    φ (descendingTriangularSolution b m a) =
      descendingTriangularSolution (fun j ↦ φ (b j)) (fun j l ↦ φ (m j l)) a := by
  intro a
  generalize hn : d - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
      rw [descendingTriangularSolution, descendingTriangularSolution, map_sub, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hax : a < x
      · simp only [hax, ↓reduceIte, map_mul]
        rw [ih (d - (x : ℕ)) (by omega) x rfl]
      · simp only [hax, ↓reduceIte, map_zero]

end Fin
