/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrices supported above a set of positions

Let `S` be a set of positions of a matrix. A matrix is *supported above* `S` if each of its nonzero
entries is weakly above and to the right of a position in `S`. Multiplying such a matrix by an upper
triangular matrix, on either side, gives a matrix that is again supported above `S`. For a single
position this is the usual pattern of upper triangular row and column operations: they move an entry
only up and to the right.

`Matrix.VanishesBelow` is another support condition with this property, for the superdiagonals of a
matrix indexed by `Fin n`.

## Main definitions

* `Matrix.IsSupportedAbove`: the nonzero entries are weakly above and to the right of a position in
  `S`.

## Main results

* `Matrix.IsSupportedAbove.mul_isUpperTriangular`, `Matrix.IsSupportedAbove.isUpperTriangular_mul`:
  multiplication by an upper triangular matrix preserves the condition.
-/

public section

namespace Matrix

variable {m n R : Type*}

section Zero

variable [LE m] [LE n] [Zero R] {S T : Set (m × n)} {A : Matrix m n R}

/-- Every nonzero entry of `A` is weakly above and to the right of a position in `S`. -/
def IsSupportedAbove (S : Set (m × n)) (A : Matrix m n R) : Prop :=
  ∀ i j, A i j ≠ 0 → ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j

/-- Unfolding `Matrix.IsSupportedAbove`. -/
theorem isSupportedAbove_iff :
    IsSupportedAbove S A ↔ ∀ i j, A i j ≠ 0 → ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j :=
  Iff.rfl

/-- Only the zero matrix is supported above the empty set. -/
@[simp]
theorem isSupportedAbove_empty_iff : IsSupportedAbove (∅ : Set (m × n)) A ↔ A = 0 := by
  simp [isSupportedAbove_iff, ← Matrix.ext_iff]

/-- The zero matrix is supported above every set. -/
@[simp]
theorem IsSupportedAbove.zero : IsSupportedAbove S (0 : Matrix m n R) :=
  fun _ _ h ↦ absurd rfl h

/-- A matrix supported above `S` is supported above every larger set. -/
theorem IsSupportedAbove.mono (hA : IsSupportedAbove S A) (h : S ⊆ T) : IsSupportedAbove T A :=
  fun i j hij ↦ (hA i j hij).imp fun _ hp ↦ ⟨h hp.1, hp.2⟩

end Zero

/-- Sums of matrices supported above `S` are supported above `S`. -/
theorem IsSupportedAbove.add [LE m] [LE n] [AddZeroClass R] {S : Set (m × n)} {A B : Matrix m n R}
    (hA : IsSupportedAbove S A) (hB : IsSupportedAbove S B) : IsSupportedAbove S (A + B) := by
  intro i j h
  by_cases hij : A i j = 0
  · exact hB i j fun h' ↦ h (by rw [Matrix.add_apply, hij, h', add_zero])
  · exact hA i j hij

/-- The negative of a matrix supported above `S` is supported above `S`. -/
theorem IsSupportedAbove.neg [LE m] [LE n] [NegZeroClass R] {S : Set (m × n)} {A : Matrix m n R}
    (hA : IsSupportedAbove S A) : IsSupportedAbove S (-A) :=
  fun i j h ↦ hA i j fun h' ↦ h (by rw [Matrix.neg_apply, h', neg_zero])

/-- Multiplying a matrix supported above `S` on the right by an upper triangular matrix gives a
matrix supported above `S`. -/
theorem IsSupportedAbove.mul_isUpperTriangular [LE m] [Fintype n] [LinearOrder n]
    [NonUnitalNonAssocSemiring R] {S : Set (m × n)} {A : Matrix m n R} {B : Matrix n n R}
    (hA : IsSupportedAbove S A) (hB : B.IsUpperTriangular) : IsSupportedAbove S (A * B) := by
  intro i j h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := A) (N := B) ▸ h)
  obtain ⟨p, hp, hi, hj⟩ := hA i k (left_ne_zero_of_mul hk)
  exact ⟨p, hp, hi, hj.trans (not_lt.1 fun hlt ↦ right_ne_zero_of_mul hk (hB hlt))⟩

/-- Multiplying a matrix supported above `S` on the left by an upper triangular matrix gives a
matrix supported above `S`. -/
theorem IsSupportedAbove.isUpperTriangular_mul [LE n] [Fintype m] [LinearOrder m]
    [NonUnitalNonAssocSemiring R] {S : Set (m × n)} {A : Matrix m n R} {B : Matrix m m R}
    (hA : IsSupportedAbove S A) (hB : B.IsUpperTriangular) : IsSupportedAbove S (B * A) := by
  intro i j h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := B) (N := A) ▸ h)
  obtain ⟨p, hp, hi, hj⟩ := hA k j (right_ne_zero_of_mul hk)
  exact ⟨p, hp, (not_lt.1 fun hlt ↦ left_ne_zero_of_mul hk (hB hlt)).trans hi, hj⟩

end Matrix
