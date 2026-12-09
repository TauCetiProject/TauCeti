/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The determinant of a scaled translation matrix

For an additive group `n`, `k : n` and a scalar `a`, the circulant matrix
`circulant (Pi.single k a)` has the single nonzero entry `a` in each column `j`, in row `k + j`.
It is `a` times the permutation matrix of the left translation by `k`, so its determinant is the
sign of that translation times `a ^ card n`. When `n` has odd order, every translation has odd
order, hence is an even permutation, and the determinant is `a ^ card n`.

Such matrices arise as leading terms: the matrix of multiplication by `c y ^ k` in
`R[X]/(X ^ n - a)`, in the basis `1, y, …, y ^ (n - 1)`, is `c` times the translation by `k`
up to the factors `a` above the diagonal.

## Main results

* `Matrix.det_circulant_single`: `det (circulant (Pi.single k a)) = sign (k + ·) * a ^ card n`.
* `Matrix.det_circulant_single_of_odd_card`: for `n` of odd order, the determinant is
  `a ^ card n`.
-/

public section

namespace Matrix

variable {α n : Type*} [CommRing α] [Fintype n] [DecidableEq n] [AddGroup n]

/-- The scaled translation matrix `circulant (Pi.single k a)` is `a` times the permutation matrix
of the left translation by `k`, so its determinant is the sign of that translation times
`a ^ card n`. -/
theorem det_circulant_single (k : n) (a : α) :
    (circulant (Pi.single k a)).det = Equiv.Perm.sign (Equiv.addLeft k) * a ^ Fintype.card n := by
  have h : circulant (Pi.single k a) = a • (Equiv.addLeft k)⁻¹.permMatrix α := by
    ext i j
    simp [Pi.single_apply, PEquiv.toMatrix_apply, sub_eq_iff_eq_add, neg_add_eq_iff_eq_add]
  rw [h, det_smul, det_permutation, Equiv.Perm.sign_inv, mul_comm]

/-- Over an additive group of odd order, the translation matrix `circulant (Pi.single k a)` has
determinant `a ^ card n`: the translation by `k` has odd order, so it is an even permutation. -/
theorem det_circulant_single_of_odd_card (hn : Odd (Fintype.card n)) (k : n) (a : α) :
    (circulant (Pi.single k a)).det = a ^ Fintype.card n := by
  have hpow : Equiv.Perm.sign (Equiv.addLeft k) ^ Fintype.card n = 1 := by
    rw [← map_pow, Equiv.nsmul_addLeft, card_nsmul_eq_zero, Equiv.addLeft_zero, Equiv.Perm.sign_one]
  have hsign : Equiv.Perm.sign (Equiv.addLeft k) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addLeft k)) with h | h
    · exact h
    · rw [h, hn.neg_one_pow] at hpow
      exact absurd hpow (by decide)
  rw [det_circulant_single, hsign, Units.val_one, Int.cast_one, one_mul]

end Matrix
