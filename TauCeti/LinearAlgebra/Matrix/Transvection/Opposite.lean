/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Algebra.Lie.Sl2.Gauss

/-!
# Products of opposite transvections

Let `x_ij(a) = 1 + a e_ij` be the elementary matrices over a commutative ring, `i ≠ j`. If
`c = 1 + ab` is invertible, then `x_ij(a) x_ji(b)` is the product of `x_ji(c⁻¹ b)`, the diagonal
matrix with entries `c` and `c⁻¹` at `i` and `j`, and `x_ij(c⁻¹ a)`. This is the matrix form of
the Gauss factorization `TauCeti.Sl2.gauss_of_mul_self_eq_zero`.

## Main result

* `Matrix.transvection_mul_transvection_eq_mul_diagonal_mul`: the relation above.
-/

public section

namespace Matrix

/-- The relation between opposite elementary matrices: if `i ≠ j` and `c = 1 + ab` has inverse `c'`,
then `x_ij(a) x_ji(b) = x_ji(c' b) h x_ij(c' a)`, where `h` is the diagonal matrix with `c` at `i`,
`c'` at `j` and `1` elsewhere. -/
theorem transvection_mul_transvection_eq_mul_diagonal_mul {n A : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] {i j : n} (hij : i ≠ j) (a b c c' : A)
    (hc : c = 1 + a * b) (hc' : c * c' = 1) (d : n → A) (hi : d i = c) (hj : d j = c')
    (hd : ∀ k, k ≠ i → k ≠ j → d k = 1) :
    transvection i j a * transvection j i b =
      transvection j i (c' * b) * diagonal d * transvection i j (c' * a) := by
  have hdiag : diagonal d = 1 + (c - 1) • (single i j (1 : A) * single j i 1) +
      (c' - 1) • (single j i (1 : A) * single i j 1) := by
    simp only [single_mul_single_same, ← diagonal_one, ← diagonal_single, ← diagonal_smul,
      diagonal_add]
    congr 1
    funext k
    obtain rfl | hki := eq_or_ne k i
    · simp [hi, hij]
    obtain rfl | hkj := eq_or_ne k j
    · simp [hj, hki]
    · simp [hd k hki hkj, hki, hkj]
  have h := TauCeti.Sl2.gauss_of_mul_self_eq_zero (E := single i j (1 : A)) (F := single j i 1)
    (by simp [hij.symm]) (by simp [hij]) (by simp) (by simp) a b
    ⟨c, c', hc', (mul_comm c' c).trans hc'⟩ hc
  rw [Units.inv_mk, Units.val_mk, Units.val_mk, ← hdiag] at h
  simpa only [transvection, smul_single, smul_eq_mul, mul_one, mul_comm c'] using h

end Matrix
