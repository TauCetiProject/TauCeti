/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# The exponents of a prime power that divide a number

Let `p` be prime, let `n ≠ 0`, and put `v = n.factorization p`. For `j ≥ 1`, `p ^ j ∣ n` holds
exactly when `j ≤ v`. Thus, if `v ≤ N`, the exponents `j ∈ [a, N]` with `p ^ j ∣ n` are the
exponents in `[a, v]`. For `a = 2` there are `v - 1` of them (natural subtraction): these are the
repeated powers of `p` in `n`. For an element `x` of a ring, weighting the
exponent `j ≥ 2` by `(x - 1) x ^ (j - 2)` instead gives the finite geometric expansion
`x ^ (v - 1) = 1 + ∑_{2 ≤ j ≤ v} (x - 1) x ^ (j - 2)`.

The hypothesis `n ≠ 0` is necessary, because each power of `p` divides `0` and
`Nat.factorization 0 = 0`. Primality is necessary too: for `p = 4` and `n = 16`, the power `4 ^ 2`
divides `n` but `n.factorization 4 = 0`.

## Main statements

* `Nat.Icc_filter_pow_dvd_eq_Icc_factorization`: `{j ∈ [a, N] | p ^ j ∣ n} = [a, v]`.
* `Nat.sum_Icc_two_ite_pow_dvd`: `∑_{j ∈ [2, N]} 1_{p ^ j ∣ n} = v - 1`.
* `Nat.one_add_sum_Icc_two_ite_pow_dvd_mul_pow`:
  `1 + ∑_{j ∈ [2, N]} 1_{p ^ j ∣ n} (x - 1) x ^ (j - 2) = x ^ (v - 1)` in every ring.

## References

* T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, web exposition,
  23 November 2014, Section 4.
-/

public section

namespace Nat

/-- For a prime `p`, `n ≠ 0` and `n.factorization p ≤ N`, the exponents `j ∈ [a, N]` with
`p ^ j ∣ n` are the exponents in `[a, n.factorization p]`. -/
theorem Icc_filter_pow_dvd_eq_Icc_factorization {n p N : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hN : n.factorization p ≤ N) (a : ℕ) :
    {j ∈ Finset.Icc a N | p ^ j ∣ n} = Finset.Icc a (n.factorization p) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hN⟩, h.2⟩⟩

/-- For a prime `p`, `n ≠ 0` and `n.factorization p ≤ N`, the number of exponents `j ∈ [2, N]`
with `p ^ j ∣ n` is `n.factorization p - 1`, with natural subtraction. -/
theorem sum_Icc_two_ite_pow_dvd {R : Type*} [AddCommMonoidWithOne R] {n p N : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (hN : n.factorization p ≤ N) :
    ∑ j ∈ Finset.Icc 2 N, (if p ^ j ∣ n then (1 : R) else 0) = (n.factorization p - 1 : ℕ) := by
  rw [Finset.sum_boole, Icc_filter_pow_dvd_eq_Icc_factorization hp hn hN, Nat.card_Icc]
  exact congrArg Nat.cast (by omega)

/-- For a prime `p`, `n ≠ 0` and `n.factorization p ≤ N`, the power `x ^ (n.factorization p - 1)`
(natural subtraction) in a ring is `1 + ∑_{j ∈ [2, N]} 1_{p ^ j ∣ n} (x - 1) x ^ (j - 2)`. This is
the finite geometric expansion of `x ^ (v - 1)` over the repeated powers `p ^ j`, `2 ≤ j ≤ v`, of
`p` that divide `n`. -/
theorem one_add_sum_Icc_two_ite_pow_dvd_mul_pow {R : Type*} [Ring R] {n p N : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (hN : n.factorization p ≤ N) (x : R) :
    1 + ∑ j ∈ Finset.Icc 2 N, (if p ^ j ∣ n then (x - 1) * x ^ (j - 2) else 0) =
      x ^ (n.factorization p - 1) := by
  rw [← Finset.sum_filter, Icc_filter_pow_dvd_eq_Icc_factorization hp hn hN,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [← Finset.mul_sum, mul_geom_sum, show n.factorization p + 1 - 2 = n.factorization p - 1 by
    omega, add_sub_cancel]

end Nat
