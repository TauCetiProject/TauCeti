/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signs in determinants of offset-indexed families

Let `x : ℤ → R` vanish at negative indices, and consider a matrix whose `(i, j)` entry is
`x (p i + q j)`, an integer row offset plus an integer column offset. This is the shape of
Toeplitz minors and of Jacobi–Trudi matrices. Inserting the sign `(-1)^(p i + q j)` into each
entry, with the exponent read as a natural number on the nonnegative entries, multiplies the
determinant by one sign per row and one per column.

## Main results

* `TauCeti.det_neg_one_pow_toNat_mul`: the signed determinant is the unsigned one times
  `∏ i, (-1)^|p i|` and `∏ j, (-1)^|q j|`.
-/

public section

namespace TauCeti

/-- Inserting the sign `(-1)^(p i + q j)` into the entries `x (p i + q j)` of an
offset-indexed determinant, where `x` vanishes at negative indices, contributes one sign
`(-1)^|p i|` per row and one sign `(-1)^|q j|` per column. -/
theorem det_neg_one_pow_toNat_mul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (x : ℤ → R) (hx : ∀ r < 0, x r = 0) (p q : ι → ℤ) :
    (Matrix.of fun i j ↦ (-1 : R) ^ (p i + q j).toNat * x (p i + q j)).det =
      (∏ i, (-1 : R) ^ (p i).natAbs) * (∏ j, (-1 : R) ^ (q j).natAbs) *
        (Matrix.of fun i j ↦ x (p i + q j)).det := by
  have hentry (i j : ι) : (-1 : R) ^ (p i + q j).toNat * x (p i + q j) =
      (-1) ^ (p i).natAbs * ((-1) ^ (q j).natAbs * x (p i + q j)) := by
    rcases lt_or_ge (p i + q j) 0 with h | h
    · simp [hx _ h]
    · have hmod : (p i + q j).toNat % 2 = ((p i).natAbs + (q j).natAbs) % 2 := by omega
      rw [← mul_assoc, ← pow_add, neg_one_pow_eq_pow_mod_two, hmod,
        ← neg_one_pow_eq_pow_mod_two]
  simp only [hentry]
  rw [mul_assoc]
  exact (Matrix.det_mul_column _
    (Matrix.of fun i j ↦ (-1 : R) ^ (q j).natAbs * x (p i + q j))).trans
      (congrArg _ (Matrix.det_mul_row _ (Matrix.of fun i j ↦ x (p i + q j))))

end TauCeti
