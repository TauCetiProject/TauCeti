/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multiplication in a basis of powers with a scalar `n`-th power

Let `S` be an algebra over `R` with a basis `1, u, …, u ^ (n - 1)` such that `u ^ n = a` is in `R`.
Then `u ^ k * u ^ j` is `u ^ (k + j)` if `k + j < n`, and `a • u ^ (k + j - n)` otherwise. So the
matrix of the multiplication by `s = ∑ c_k u ^ k` is the `a`-twisted circulant matrix: its entry at
`(i, j)` is `c_(i - j)` for `j ≤ i` and `a * c_(i - j)` for `i < j`, with `i - j` read modulo `n`.

Examples are `R[X]/(X ^ n - a)` with the class of `X`, and power series or Laurent series in `u`
over the series in `u ^ n`.

## Main results

* `Module.Basis.repr_mul_apply_of_pow_eq`: the coordinates of the product of two basis vectors.
* `Module.Basis.leftMulMatrix_apply_of_pow_eq`: the matrix of a multiplication.
-/

public section

namespace Module.Basis

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] {n : ℕ}
  (b : Basis (Fin n) R S) {u : S} (hb : ∀ i, b i = u ^ (i : ℕ)) {a : R}
  (hu : u ^ n = algebraMap R S a)

include hb hu

/-- In a basis of powers `u ^ i`, `i < n`, with `u ^ n = a` a scalar, the product of `u ^ k` and
`u ^ j` has the single coordinate `1` at `k + j` if `k + j < n`, and `a` at `k + j - n` otherwise.
In both cases the coordinate at `i` is nonzero only if `k = i - j` in `Fin n`. -/
theorem repr_mul_apply_of_pow_eq (i j k : Fin n) :
    b.repr (b k * b j) i = (if j ≤ i then 1 else a) * if k = i - j then 1 else 0 := by
  have hk : k = i - j ↔ (i : ℕ) = k + j ∨ (i : ℕ) + n = k + j := by
    rw [Fin.ext_iff]
    rcases le_or_gt j i with h | h
    · rw [Fin.coe_sub_iff_le.mpr h]
      omega
    · rw [Fin.coe_sub_iff_lt.mpr h]
      omega
  rcases lt_or_ge ((k : ℕ) + j) n with h | h
  · have key : b k * b j = b ⟨k + j, h⟩ := by simp only [hb, pow_add]
    simp only [key, repr_self_apply, hk, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | (exfalso; omega) | simp
  · have key : b k * b j = a • b ⟨k + j - n, by omega⟩ := by
      simp only [hb, Algebra.smul_def, ← hu, ← pow_add, Nat.add_sub_cancel' h]
    simp only [key, map_smul, smul_apply, repr_self_apply, hk, Fin.ext_iff, Fin.le_def]
    split_ifs <;> first | (exfalso; omega) | simp

/-- **The matrix of a multiplication in a basis of powers** `u ^ i`, `i < n`, with `u ^ n = a` a
scalar, is the `a`-twisted circulant matrix: its entry at `(i, j)` is the coordinate of `s` at
`i - j` (in `Fin n`), multiplied by `a` when `i < j`. -/
theorem leftMulMatrix_apply_of_pow_eq (s : S) (i j : Fin n) :
    Algebra.leftMulMatrix b s i j = (if j ≤ i then 1 else a) * b.repr s (i - j) := by
  conv_lhs => rw [← b.sum_repr s]
  rw [map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Algebra.leftMulMatrix_eq_repr_mul, b.repr_mul_apply_of_pow_eq hb hu, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp [mul_comm]

end Module.Basis
