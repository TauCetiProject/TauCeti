/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Lah
import TauCeti.Algebra.BigOperators.TriangularInversion
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.Stirling.Basic

/-!
# The inverse of the Lah triangle

The Lah numbers `L(n, k) = Nat.lah n k` express the rising factorials in the basis of the falling
factorials, and the signed Lah numbers `(-1)^(n-k) L(n, k)` express the falling factorials in the
basis of the rising ones. Composing the two changes of basis shows that the two triangles are
mutually inverse:
`∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ = ∑ₖ L(n, k) (-1)^(k-m) L(k, m)`.

The first relation is read off from the coordinates of the falling factorial `X^(n↓)` in the
falling-factorial basis, which `TauCeti.eq_sum_coeff_mul_stirlingSecond` computes; the second
follows from the first, because for `m ≤ k ≤ n` the two signs differ by the factor `(-1)^(n-m)`.

With the sign split as `(-1)^(n-k) = (-1)^n (-1)^k` for `k ≤ n`, the first relation says that the
triangle `((-1)^n L(n, k))` is its own inverse. So the transform `bₙ = ∑ₖ (-1)^n L(n, k) aₖ` of
sequences in an additive commutative group is an involution.

## Main results

* `Nat.sum_neg_one_pow_mul_lah_mul_lah`: the matrices `((-1)^(n-k) L(n, k))` and `(L(n, k))`
  are mutually inverse, that is `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ` and
  `∑ₖ L(n, k) (-1)^(k-m) L(k, m) = δₙₘ`.
* `Nat.sum_neg_one_pow_mul_lah_mul_neg_one_pow_mul_lah`: the matrix `((-1)^n L(n, k))` is its own
  inverse.
* `TauCeti.forall_eq_sum_neg_one_pow_mul_lah_iff`: Lah inversion,
  `bₙ = ∑ₖ (-1)^n L(n, k) aₖ` for all `n` if and only if `aₙ = ∑ₖ (-1)^n L(n, k) bₖ` for all `n`.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Chapter III, Exercise 2(3).
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 8.18,
  equation (8.53) at `s = -1`.
* M. Aigner, *A Course in Enumeration*, Springer, 2007, Exercise 2.41.
-/

public section

open Polynomial Finset

namespace Nat

/-- The signed Lah triangle `((-1)^(n-k) L(n, k))` is a left inverse of the Lah triangle
`(L(n, k))`: `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ`. -/
private theorem sum_neg_one_pow_mul_lah_mul_lah_aux (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lah n k : ℤ) * lah k m =
      if n = m then 1 else 0 := by
  obtain hm | hm := lt_or_ge n m
  · simp only [hm.ne, ↓reduceIte]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [lah_eq_zero_of_lt ((mem_range_succ_iff.mp hk).trans_lt hm), Nat.cast_zero, mul_zero]
  · -- The sums over `k` are the coordinates of `X^(n↓)` in the falling-factorial basis.
    have key : descPochhammer ℤ n = ∑ j ∈ range (n + 1),
        C (∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lah n k : ℤ) * lah k j) *
          descPochhammer ℤ j := by
      simp_rw [map_sum, sum_mul]
      rw [sum_comm]
      conv_lhs => rw [TauCeti.descPochhammer_eq_sum_lah]
      refine sum_congr rfl fun k hk ↦ ?_
      have hext : ∑ j ∈ range (k + 1), (lah k j : ℤ[X]) * descPochhammer ℤ j =
          ∑ j ∈ range (n + 1), (lah k j : ℤ[X]) * descPochhammer ℤ j :=
        sum_subset (range_subset_range.mpr (mem_range.mp hk)) fun j _ hj ↦ by
          rw [lah_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul]
      rw [TauCeti.ascPochhammer_eq_sum_lah, hext, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
    refine (TauCeti.eq_sum_coeff_mul_stirlingSecond key hm).trans ?_
    simp_rw [TauCeti.coeff_descPochhammer, Int.cast_id]
    exact TauCeti.sum_signedStirlingFirst_mul_stirlingSecond n m

/-- The signed Lah triangle `((-1)^(n-k) L(n, k))` and the Lah triangle `(L(n, k))` are mutually
inverse: `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ` and `∑ₖ L(n, k) (-1)^(k-m) L(k, m) = δₙₘ`. -/
theorem sum_neg_one_pow_mul_lah_mul_lah (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lah n k : ℤ) * lah k m =
        (if n = m then 1 else 0) ∧
      ∑ k ∈ range (n + 1), (lah n k : ℤ) * ((-1) ^ (k - m) * lah k m) =
        (if n = m then 1 else 0) := by
  refine ⟨sum_neg_one_pow_mul_lah_mul_lah_aux n m, ?_⟩
  -- For `m ≤ k ≤ n` the signs differ by the factor `(-1)^(n-m)`; the other terms vanish.
  have h : ∑ k ∈ range (n + 1), (lah n k : ℤ) * ((-1) ^ (k - m) * lah k m) =
      (-1) ^ (n - m) *
        ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * lah n k : ℤ) * lah k m := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain hkm | hkm := lt_or_ge k m
    · simp [lah_eq_zero_of_lt hkm]
    · have hkn : k ≤ n := mem_range_succ_iff.mp hk
      have hpow : (-1 : ℤ) ^ (n - m) * (-1) ^ (n - k) = (-1) ^ (k - m) := by
        rw [← Nat.sub_add_sub_cancel hkn hkm, TauCeti.neg_one_pow_add_mul_neg_one_pow]
      rw [← hpow]
      ring
  rw [h, sum_neg_one_pow_mul_lah_mul_lah_aux]
  split_ifs with hnm
  · simp [hnm]
  · simp

/-- The triangle `((-1)^n L(n, k))` is its own inverse:
`∑ₖ (-1)^n L(n, k) (-1)^k L(k, m) = δₙₘ`. -/
theorem sum_neg_one_pow_mul_lah_mul_neg_one_pow_mul_lah (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ n * lah n k : ℤ) * ((-1) ^ k * lah k m) =
      if n = m then 1 else 0 := by
  rw [← (sum_neg_one_pow_mul_lah_mul_lah n m).1]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← TauCeti.neg_one_pow_add_eq_sub (mem_range_succ_iff.mp hk)]
  ring

end Nat

namespace TauCeti

/-- **Lah inversion**: for sequences `a, b` in an additive commutative group,
`bₙ = ∑ₖ (-1)^n L(n, k) aₖ` for all `n` if and only if `aₙ = ∑ₖ (-1)^n L(n, k) bₖ` for all `n`. -/
theorem forall_eq_sum_neg_one_pow_mul_lah_iff {M : Type*} [AddCommGroup M] (a b : ℕ → M) :
    (∀ n, b n = ∑ k ∈ range (n + 1), ((-1) ^ n * Nat.lah n k : ℤ) • a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), ((-1) ^ n * Nat.lah n k : ℤ) • b k := by
  -- The two directions are the same statement with `a` and `b` exchanged.
  have key {a b : ℕ → M} :
      (∀ n, b n = ∑ k ∈ range (n + 1), ((-1) ^ n * Nat.lah n k : ℤ) • a k) →
        ∀ n, a n = ∑ k ∈ range (n + 1), ((-1) ^ n * Nat.lah n k : ℤ) • b k :=
    eq_sum_of_eq_sum_of_lowerTriangular
      (fun k j hkj ↦ by rw [Nat.lah_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero])
      fun n m _ ↦ Nat.sum_neg_one_pow_mul_lah_mul_neg_one_pow_mul_lah n m
  exact ⟨key, key⟩

end TauCeti
