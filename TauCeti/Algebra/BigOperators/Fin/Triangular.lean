/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Descending triangular recursion on finite tuples

This file defines backward substitution for the finite recurrence
`q a = b a - ∑ x, if a < x then q x * m x a else 0`. It reads only the entries `m x a`
with `a < x`, multiplying them on the left by `q x`; the diagonal and the entries with `x ≤ a`
are ignored. This solves, from the top coefficient down, the coefficient equations that remain
after the leading coefficient of a polynomial has been fixed.
-/

open scoped BigOperators

public noncomputable section

namespace Fin

/-- Backward substitution on `Fin n` for
`q a = b a - ∑ x, if a < x then q x * m x a else 0`.

Only `m x a` with `a < x` is read, and `q x` multiplies `m x a` on the left. The diagonal and
the entries with `x ≤ a` are ignored. -/
def descendingTriangularSolution {A : Type*} [AddCommMonoid A] [Sub A] [Mul A] {n : ℕ}
    (b : Fin n → A) (m : Fin n → Fin n → A) (a : Fin n) : A :=
  b a - ∑ x, if a < x then descendingTriangularSolution b m x * m x a else 0
termination_by n - (a : ℕ)
decreasing_by
  omega

/-- The defining equation for descending triangular backward substitution. -/
theorem descendingTriangularSolution_eq {A : Type*} [AddCommMonoid A] [Sub A] [Mul A] {n : ℕ}
    (b : Fin n → A) (m : Fin n → Fin n → A) (a : Fin n) :
    descendingTriangularSolution b m a =
      b a - ∑ x, if a < x then descendingTriangularSolution b m x * m x a else 0 := by
  rw [descendingTriangularSolution]

/-- At the final index, descending triangular backward substitution returns the inhomogeneous
term. -/
@[simp]
theorem descendingTriangularSolution_last {A : Type*} [AddCommGroup A] [Mul A] {d : ℕ}
    (b : Fin (d + 1) → A)
    (m : Fin (d + 1) → Fin (d + 1) → A) :
    descendingTriangularSolution b m (Fin.last d) = b (Fin.last d) := by
  rw [descendingTriangularSolution_eq]
  have hsum :
      (∑ x, if Fin.last d < x then descendingTriangularSolution b m x * m x (Fin.last d)
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [not_lt_of_ge (Fin.le_last x)]
  rw [hsum, sub_zero]

/-- The descending triangular recursion has a unique solution. -/
theorem eq_descendingTriangularSolution {A : Type*} [AddCommMonoid A] [Sub A] [Mul A] {n : ℕ}
    (b : Fin n → A) (m : Fin n → Fin n → A) (q : Fin n → A)
    (hq : ∀ a, q a = b a - ∑ x, if a < x then q x * m x a else 0) :
    q = descendingTriangularSolution b m := by
  funext a
  induction a using WellFoundedGT.induction with
  | ind a ih =>
      rw [hq, descendingTriangularSolution]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hax : a < x
      · simp only [hax, ↓reduceIte]
        rw [ih x hax]
      · simp only [hax, ↓reduceIte]

end Fin

/-- Descending triangular backward substitution commutes with maps preserving addition and
multiplication. -/
@[simp]
theorem map_descendingTriangularSolution {A B F : Type*} [AddCommGroup A] [Mul A]
    [AddCommGroup B] [Mul B] [FunLike F A B] [AddMonoidHomClass F A B] [MulHomClass F A B]
    (φ : F) {n : ℕ} (b : Fin n → A) (m : Fin n → Fin n → A) (a : Fin n) :
    φ (Fin.descendingTriangularSolution b m a) =
      Fin.descendingTriangularSolution (fun j ↦ φ (b j)) (fun j l ↦ φ (m j l)) a := by
  apply congrFun
    (Fin.eq_descendingTriangularSolution _ _
      (fun j ↦ φ (Fin.descendingTriangularSolution b m j)) ?_) a
  intro j
  rw [Fin.descendingTriangularSolution_eq, map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hjx : j < x
  · simp only [hjx, ↓reduceIte, map_mul]
  · simp only [hjx, ↓reduceIte, map_zero]
