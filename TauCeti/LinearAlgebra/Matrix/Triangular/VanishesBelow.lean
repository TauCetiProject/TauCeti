/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrices vanishing below a superdiagonal

A square matrix `M` indexed by `Fin n` vanishes strictly below its `r`-th superdiagonal when its
entries `M i j` with `j < i + r` are zero. For `r = 0` this is no condition, and for `r = 1` it
says that `M` is strictly upper triangular. These conditions are closed under sums and
differences, and products add them: if `M` vanishes below the `r`-th superdiagonal and `N` below
the `s`-th, then `M * N` vanishes below the `(r + s)`-th. This is the matrix calculation behind
the lower central series of the upper-unitriangular groups.

## Main declarations

* `Matrix.VanishesBelow`: a matrix vanishes strictly below its `r`-th superdiagonal.
* `Matrix.VanishesBelow.mul`: products add the number of forced zero superdiagonals.
* `Matrix.VanishesBelow.mul_isUpperTriangular`: right multiplication by an upper-triangular
  matrix preserves it.
-/

public section

namespace Matrix

universe u

variable {R : Type u} {n : ℕ}

section Zero

variable [Zero R]

/-- A matrix vanishes strictly below its `r`-th superdiagonal: its entries `M i j` with
`j < i + r` are zero. This is the calculation behind
`TauCeti.UpperUnitriangularGroup.superdiagonalSubgroup`. -/
def VanishesBelow (r : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + r → M i j = 0

/-- Unfolding `VanishesBelow`. -/
theorem vanishesBelow_iff {r : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    VanishesBelow r M ↔ ∀ i j, j.val < i.val + r → M i j = 0 :=
  Iff.rfl

/-- An entry strictly below the `r`-th superdiagonal of a matrix vanishing there is zero. -/
theorem VanishesBelow.apply_eq_zero {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) {i j : Fin n} (hij : j.val < i.val + r) : M i j = 0 :=
  hM i j hij

/-- The zero matrix vanishes below every superdiagonal. -/
theorem VanishesBelow.zero (r : ℕ) :
    VanishesBelow (R := R) r (0 : Matrix (Fin n) (Fin n) R) := by
  intro i j _
  rfl

/-- Vanishing below the `s`-th superdiagonal implies vanishing below the `r`-th for `r ≤ s`. -/
theorem VanishesBelow.mono {r s : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow s M) (hrs : r ≤ s) : VanishesBelow r M := by
  intro i j hij
  exact hM i j (by omega)

end Zero

/-- Sums preserve the number of forced zero superdiagonals. -/
theorem VanishesBelow.add [AddZeroClass R] {r : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow r N) :
    VanishesBelow r (M + N) := by
  intro i j hij
  simp [hM i j hij, hN i j hij]

/-- Negation preserves the number of forced zero superdiagonals. -/
theorem VanishesBelow.neg [NegZeroClass R] {r : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) : VanishesBelow r (-M) := by
  intro i j hij
  simp [hM i j hij]

/-- Differences preserve the number of forced zero superdiagonals. -/
theorem VanishesBelow.sub [SubNegZeroMonoid R] {r : ℕ} {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow r N) :
    VanishesBelow r (M - N) := by
  intro i j hij
  simp [hM i j hij, hN i j hij]

/-- Products add the number of forced zero superdiagonals. -/
theorem VanishesBelow.mul [NonUnitalNonAssocSemiring R] {r s : ℕ}
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : VanishesBelow r M) (hN : VanishesBelow s N) :
    VanishesBelow (r + s) (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k.val < i.val + r
  · rw [hM i k hik, zero_mul]
  · rw [hN k j (by omega), mul_zero]

/-- Right multiplication by an upper-triangular matrix preserves the number of forced zero
superdiagonals. -/
theorem VanishesBelow.mul_isUpperTriangular [NonUnitalNonAssocSemiring R] {r : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (hM : VanishesBelow r M)
    (hN : N.IsUpperTriangular) : VanishesBelow r (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k.val < i.val + r
  · rw [hM i k hik, zero_mul]
  · have hjk : j < k := by omega
    rw [hN hjk, mul_zero]

end Matrix
