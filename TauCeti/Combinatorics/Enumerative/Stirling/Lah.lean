/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Lah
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

## Main results

* `TauCeti.sum_neg_one_pow_mul_lah_mul_lah`: the matrices `((-1)^(n-k) L(n, k))` and `(L(n, k))`
  are mutually inverse, that is `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ` and
  `∑ₖ L(n, k) (-1)^(k-m) L(k, m) = δₙₘ`.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Chapter III, Exercise 2(3).
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 8.18,
  equation (8.53) at `s = -1`.
* M. Aigner, *A Course in Enumeration*, Springer, 2007, Exercise 2.41.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The signed Lah triangle `((-1)^(n-k) L(n, k))` is a left inverse of the Lah triangle
`(L(n, k))`: `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ`. -/
private theorem sum_neg_one_pow_mul_lah_mul_lah_aux (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * Nat.lah n k : ℤ) * Nat.lah k m =
      if n = m then 1 else 0 := by
  obtain hm | hm := lt_or_ge n m
  · simp only [hm.ne, ↓reduceIte]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [Nat.lah_eq_zero_of_lt ((mem_range_succ_iff.mp hk).trans_lt hm), Nat.cast_zero, mul_zero]
  · -- The sums over `k` are the coordinates of `X^(n↓)` in the falling-factorial basis.
    have key : descPochhammer ℤ n = ∑ j ∈ range (n + 1),
        C (∑ k ∈ range (n + 1), ((-1) ^ (n - k) * Nat.lah n k : ℤ) * Nat.lah k j) *
          descPochhammer ℤ j := by
      simp_rw [map_sum, sum_mul]
      rw [sum_comm]
      conv_lhs => rw [descPochhammer_eq_sum_lah]
      refine sum_congr rfl fun k hk ↦ ?_
      have hext : ∑ j ∈ range (k + 1), (Nat.lah k j : ℤ[X]) * descPochhammer ℤ j =
          ∑ j ∈ range (n + 1), (Nat.lah k j : ℤ[X]) * descPochhammer ℤ j :=
        sum_subset (range_subset_range.mpr (mem_range.mp hk)) fun j _ hj ↦ by
          rw [Nat.lah_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul]
      rw [ascPochhammer_eq_sum_lah, hext, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
    refine (eq_sum_coeff_mul_stirlingSecond key hm).trans ?_
    simp_rw [coeff_descPochhammer, Int.cast_id]
    exact sum_signedStirlingFirst_mul_stirlingSecond n m

/-- The signed Lah triangle `((-1)^(n-k) L(n, k))` and the Lah triangle `(L(n, k))` are mutually
inverse: `∑ₖ (-1)^(n-k) L(n, k) L(k, m) = δₙₘ` and `∑ₖ L(n, k) (-1)^(k-m) L(k, m) = δₙₘ`. -/
theorem sum_neg_one_pow_mul_lah_mul_lah (n m : ℕ) :
    ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * Nat.lah n k : ℤ) * Nat.lah k m =
        (if n = m then 1 else 0) ∧
      ∑ k ∈ range (n + 1), (Nat.lah n k : ℤ) * ((-1) ^ (k - m) * Nat.lah k m) =
        (if n = m then 1 else 0) := by
  refine ⟨sum_neg_one_pow_mul_lah_mul_lah_aux n m, ?_⟩
  -- For `m ≤ k ≤ n` the signs differ by the factor `(-1)^(n-m)`; the other terms vanish.
  have h : ∑ k ∈ range (n + 1), (Nat.lah n k : ℤ) * ((-1) ^ (k - m) * Nat.lah k m) =
      (-1) ^ (n - m) *
        ∑ k ∈ range (n + 1), ((-1) ^ (n - k) * Nat.lah n k : ℤ) * Nat.lah k m := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain hkm | hkm := lt_or_ge k m
    · simp [Nat.lah_eq_zero_of_lt hkm]
    · have hkn : k ≤ n := mem_range_succ_iff.mp hk
      have hpow : (-1 : ℤ) ^ (n - m) * (-1) ^ (n - k) = (-1) ^ (k - m) := by
        rw [← pow_add, show n - m + (n - k) = k - m + 2 * (n - k) by omega, pow_add, pow_mul]
        simp
      rw [← hpow]
      ring
  rw [h, sum_neg_one_pow_mul_lah_mul_lah_aux]
  split_ifs with hnm
  · simp [hnm]
  · simp

end TauCeti
