/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Leslie matrices and their characteristic polynomial

The **Leslie matrix** `leslie n f s` of size `n` is the projection matrix of an age-structured
population with `n` age classes `0, ..., n - 1`: age class `j` has fertility `f j` and survival
probability `s j`. Its first row is `f 0, ..., f (n - 1)`, its entry at `(j + 1, j)` is `s j`, and
all other entries are `0`. Only `f j` for `j < n` and `s j` for `j + 1 < n` enter the matrix.

The **survivorship** `survivorship s a = s 0 * ... * s (a - 1)` is the probability to survive to
age class `a`, with `survivorship s 0 = 1`. The **net maternity** `leslieMaternity n f s` of the
Leslie matrix is `f (a - 1) * survivorship s (a - 1)` at the ages `1 ≤ a ≤ n` and `0` at all
other ages.

The characteristic polynomial of `leslie n f s` is
`X ^ n - ∑_{a < n} f a * survivorship s a * X ^ (n - 1 - a)`, for all fertilities and survival
probabilities in a commutative ring (`TauCeti.charpoly_leslie`). By `TauCeti.leslieMaternity_succ`,
the coefficient `f a * survivorship s a` is the net maternity at the age `a + 1`
(`TauCeti.charpoly_leslie_eq_sub_sum_leslieMaternity`).

## Main definitions

* `TauCeti.leslie n f s`: the Leslie matrix of size `n`.
* `TauCeti.survivorship s a`: the survivorship to age `a`.
* `TauCeti.leslieMaternity n f s`: the net maternity of the Leslie matrix.

## Main statements

* `TauCeti.charpoly_leslie_succ`: the recurrence
  `charpoly (leslie (n + 1) f s) = X * charpoly (leslie n f s) - C (f n * survivorship s n)`.
* `TauCeti.charpoly_leslie`: the characteristic polynomial of a Leslie matrix.
* `TauCeti.charpoly_leslie_eq_sub_sum_leslieMaternity`: the same polynomial with the net
  maternity as coefficients.

## References

* B. Boldin, O. Diekmann, J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, J. Difference Equ. Appl. (2023); arXiv:2306.09193v2: §2.1
  ((2.1)-(2.8), Theorem 2.1, pp. 4-6), §3.1 ((3.18)-(3.28) and Example 3.1, pp. 13-15).
-/

public section

open Finset Matrix Polynomial

namespace TauCeti

variable {R : Type*}

section Defs

/-- The **Leslie matrix** of size `n` with fertilities `f` and survival probabilities `s`: the
entry at `(0, j)` is `f j`, the entry at `(j + 1, j)` is `s j`, and all other entries are `0`. -/
def leslie [AddZeroClass R] (n : ℕ) (f s : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    (if (i : ℕ) = 0 then f j else 0) + (if (i : ℕ) = (j : ℕ) + 1 then s j else 0)

/-- The entries of a Leslie matrix. -/
@[simp]
theorem leslie_apply [AddZeroClass R] (n : ℕ) (f s : ℕ → R) (i j : Fin n) :
    leslie n f s i j =
      (if (i : ℕ) = 0 then f j else 0) + (if (i : ℕ) = (j : ℕ) + 1 then s j else 0) :=
  (rfl)

/-- Deleting the last row and the last column of a Leslie matrix gives the Leslie matrix of one
size less. -/
@[simp]
theorem submatrix_leslie_castSucc [AddZeroClass R] (n : ℕ) (f s : ℕ → R) :
    (leslie (n + 1) f s).submatrix Fin.castSucc Fin.castSucc = leslie n f s := by
  ext i j
  simp

/-- The **survivorship** to age `a`: the product `s 0 * s 1 * ... * s (a - 1)`. -/
def survivorship [CommMonoid R] (s : ℕ → R) (a : ℕ) : R :=
  ∏ m ∈ range a, s m

/-- The survivorship to age `a` is the product of the survival probabilities `s m` for `m < a`. -/
theorem survivorship_def [CommMonoid R] (s : ℕ → R) (a : ℕ) :
    survivorship s a = ∏ m ∈ range a, s m :=
  (rfl)

/-- The survivorship to age `0` is `1`. -/
@[simp]
theorem survivorship_zero [CommMonoid R] (s : ℕ → R) : survivorship s 0 = 1 :=
  prod_range_zero s

/-- The survivorship to age `a + 1` is the survivorship to age `a` times `s a`. -/
theorem survivorship_succ [CommMonoid R] (s : ℕ → R) (a : ℕ) :
    survivorship s (a + 1) = survivorship s a * s a :=
  prod_range_succ s a

/-- The **net maternity** of the Leslie matrix of size `n`: at the age `a` with `1 ≤ a ≤ n` it is
`f (a - 1) * survivorship s (a - 1)`, and it is `0` at the age `0` and at the ages above `n`. -/
def leslieMaternity [CommMonoidWithZero R] (n : ℕ) (f s : ℕ → R) (a : ℕ) : R :=
  if 0 < a ∧ a ≤ n then f (a - 1) * survivorship s (a - 1) else 0

/-- The net maternity at the age `a` is `f (a - 1) * survivorship s (a - 1)` for `1 ≤ a ≤ n`
and `0` otherwise. -/
theorem leslieMaternity_def [CommMonoidWithZero R] (n : ℕ) (f s : ℕ → R) (a : ℕ) :
    leslieMaternity n f s a = if 0 < a ∧ a ≤ n then f (a - 1) * survivorship s (a - 1) else 0 :=
  (rfl)

/-- The net maternity at the age `0` is `0`. -/
@[simp]
theorem leslieMaternity_zero [CommMonoidWithZero R] (n : ℕ) (f s : ℕ → R) :
    leslieMaternity n f s 0 = 0 := by
  simp [leslieMaternity_def]

/-- The net maternity at the age `a + 1` is `f a * survivorship s a` for `a < n` and `0`
otherwise. -/
@[simp]
theorem leslieMaternity_succ [CommMonoidWithZero R] (n : ℕ) (f s : ℕ → R) (a : ℕ) :
    leslieMaternity n f s (a + 1) = if a < n then f a * survivorship s a else 0 := by
  simp [leslieMaternity_def]

end Defs

section Charpoly

variable [CommRing R]

/-- The minor of `charmatrix (leslie (n + 1) f s)` without its first row and its last column has
the determinant `(-1) ^ n * C (survivorship s n)`. -/
private theorem det_submatrix_succ_castSucc_charmatrix_leslie (n : ℕ) (f s : ℕ → R) :
    ((leslie (n + 1) f s).charmatrix.submatrix Fin.succ Fin.castSucc).det =
      (-1) ^ n * C (survivorship s n) := by
  have hne (i j : Fin n) (h : (j : ℕ) ≤ i) : (Fin.succ i) ≠ Fin.castSucc j := by
    rw [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  -- The minor is upper triangular with the diagonal entries `-C (s 0), ..., -C (s (n - 1))`.
  rw [det_of_isUpperTriangular]
  · have hdiag (i : Fin n) : (leslie (n + 1) f s).charmatrix (Fin.succ i) (Fin.castSucc i) =
        -C (s i) := by
      rw [charmatrix_apply_ne _ _ _ (hne i i le_rfl)]
      simp
    simp only [submatrix_apply, hdiag, prod_neg, card_univ, Fintype.card_fin, ← map_prod,
      survivorship_def, Fin.prod_univ_eq_prod_range (fun i => s i) n]
  · intro i j hij
    rw [submatrix_apply, charmatrix_apply_ne _ _ _ (hne i j (le_of_lt hij))]
    have hij' : (j : ℕ) < i := hij
    simp [hij'.ne']

/-- **The recurrence of the characteristic polynomials of Leslie matrices.** Expanding along the
last column gives
`charpoly (leslie (n + 1) f s) = X * charpoly (leslie n f s) - C (f n * survivorship s n)`. -/
theorem charpoly_leslie_succ (n : ℕ) (f s : ℕ → R) :
    (leslie (n + 1) f s).charpoly =
      X * (leslie n f s).charpoly - C (f n * survivorship s n) := by
  rcases n with _ | n
  · simp [charpoly]
  set A := (leslie (n + 2) f s).charmatrix
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) :=
    (Fin.last_pos : (0 : Fin (n + 2)) < Fin.last (n + 1)).ne
  have hcol (i : Fin (n + 2)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last (n + 1)) :
      A i (Fin.last (n + 1)) = 0 := by
    have hi0' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi : (i : ℕ) ≠ n + 1 + 1 := by omega
    simp [A, charmatrix_apply_ne _ _ _ hil, hi0', hi]
  have hA0 : A 0 (Fin.last (n + 1)) = -C (f (n + 1)) := by
    simp [A]
  have hAl : A (Fin.last (n + 1)) (Fin.last (n + 1)) = X := by
    simp [A]
  have hminor : (A.submatrix Fin.castSucc Fin.castSucc).det = (leslie (n + 1) f s).charpoly := by
    rw [← charmatrix_submatrix _ (Fin.castSucc_injective _), submatrix_leslie_castSucc, charpoly]
  have hev : (-1 : R[X]) ^ (n + 1 + (n + 1)) = 1 := Even.neg_one_pow ⟨n + 1, rfl⟩
  have hsign : ((-1 : R[X]) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← pow_add, hev]
  rw [charpoly, det_succ_column A (Fin.last (n + 1)),
    Fintype.sum_eq_add 0 (Fin.last (n + 1)) h0
      (fun i hi => by rw [hcol i hi.1 hi.2, mul_zero, zero_mul])]
  rw [Fin.succAbove_zero, Fin.succAbove_last, hA0, hAl, hminor,
    det_submatrix_succ_castSucc_charmatrix_leslie, Fin.val_zero, Fin.val_last,
    hev, survivorship_succ, zero_add]
  simp only [map_mul]
  linear_combination (-(C (f (n + 1)) * C (survivorship s n) * C (s n))) * hsign

/-- **The characteristic polynomial of a Leslie matrix.** For all fertilities `f` and survival
probabilities `s` in a commutative ring,
`charpoly (leslie n f s) = X ^ n - ∑_{a < n} C (f a * survivorship s a) * X ^ (n - 1 - a)`. -/
theorem charpoly_leslie (n : ℕ) (f s : ℕ → R) :
    (leslie n f s).charpoly =
      X ^ n - ∑ a ∈ range n, C (f a * survivorship s a) * X ^ (n - 1 - a) := by
  induction n with
  | zero => simp [charpoly_isEmpty]
  | succ n ih =>
    have hsum : X * ∑ a ∈ range n, C (f a * survivorship s a) * X ^ (n - 1 - a) =
        ∑ a ∈ range n, C (f a * survivorship s a) * X ^ (n + 1 - 1 - a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      -- `a < n`, so the truncated subtraction `n - 1 - a` does not stop at `0`.
      have hexp : n + 1 - 1 - a = n - 1 - a + 1 := by
        have := mem_range.1 ha
        omega
      rw [hexp, pow_succ]
      ring
    rw [charpoly_leslie_succ, ih, sum_range_succ, mul_sub, hsum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one, pow_succ']
    ring

/-- **The characteristic polynomial of a Leslie matrix in terms of its net maternity.**
`charpoly (leslie n f s) = X ^ n - ∑_{a < n} C (leslieMaternity n f s (a + 1)) * X ^ (n - 1 - a)`.
-/
theorem charpoly_leslie_eq_sub_sum_leslieMaternity (n : ℕ) (f s : ℕ → R) :
    (leslie n f s).charpoly =
      X ^ n - ∑ a ∈ range n, C (leslieMaternity n f s (a + 1)) * X ^ (n - 1 - a) := by
  rw [charpoly_leslie]
  congr 1
  exact sum_congr rfl fun a ha => by simp [mem_range.1 ha]

end Charpoly

end TauCeti
