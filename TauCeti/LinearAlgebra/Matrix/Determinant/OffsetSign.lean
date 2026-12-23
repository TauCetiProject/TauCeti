/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signs and powers in determinants of offset-indexed families

Let `x : ℤ → R` vanish at negative indices, and consider a matrix whose `(i, j)` entry is
`x (p i + q j)`, an integer row offset plus an integer column offset. This is the shape of
Toeplitz minors and of Jacobi–Trudi matrices. Inserting the sign `(-1)^(p i + q j)` into each
entry, with the exponent read as a natural number on the nonnegative entries, multiplies the
determinant by one sign per row and one per column. Inserting the power `u^(p i + q j)` of any
element `u` instead multiplies the determinant by a single power of `u`, whose exponent is the sum
of all the offsets.

## Main results

* `TauCeti.det_neg_one_pow_toNat_mul`: the signed determinant is the unsigned one times
  `∏ i, (-1)^|p i|` and `∏ j, (-1)^|q j|`.
* `Matrix.det_pow_toNat_mul`: the determinant with the powers `u^(p i + q j)` inserted is the
  original one times `u^(∑ i, p i + ∑ j, q j)`.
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

namespace Matrix

/-- Let `A` be a square matrix whose `(i, j)` entry vanishes when `p i + q j < 0`. Inserting the
power `u^(p i + q j)` into each entry, with the exponent read as a natural number, multiplies the
determinant by `u^(∑ i, p i + ∑ j, q j)`. When the total offset `∑ i, p i + ∑ j, q j` is negative
both determinants vanish. -/
theorem det_pow_toNat_mul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p q : ι → ℤ) (hA : ∀ i j, p i + q j < 0 → A i j = 0) (u : R) :
    (of fun i j ↦ u ^ (p i + q j).toNat * A i j).det =
      u ^ (∑ i, p i + ∑ j, q j).toNat * A.det := by
  rw [det_apply', det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [of_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  by_cases h : ∀ j, 0 ≤ p (σ j) + q j
  · have hsum : ((∑ j, (p (σ j) + q j).toNat : ℕ) : ℤ) = ∑ i, p i + ∑ j, q j := by
      rw [← Equiv.sum_comp σ p, ← Finset.sum_add_distrib, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (h j)
    rw [← hsum, Int.toNat_natCast, mul_left_comm]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hprod : ∏ j, A (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hA _ _ (not_le.mp hj))
    simp only [hprod, mul_zero]

end Matrix
