/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Choose.Basic

/-!
# Upper-index Vandermonde convolution

This file proves the convolution identity for binomial coefficients whose *lower* index is
fixed and whose upper index runs along an antidiagonal:

```text
  ∑_{i + j = n} C(a + i, a) * C(b + j, b) = C(a + b + 1 + n, a + b + 1).
```

It is the coefficient identity behind `(1 - X)⁻⁽ᵃ⁺¹⁾ * (1 - X)⁻⁽ᵇ⁺¹⁾ = (1 - X)⁻⁽ᵃ⁺ᵇ⁺²⁾`, and
generalizes Mathlib's hockey-stick identity `Finset.sum_antidiagonal_choose_add` (the case
`b = 0`). In probability it normalizes the negative hypergeometric law: placing the `(a + 1)`st
of `a + b + 1` marked objects at position `a + 1 + i` among `a + b + 1 + n` objects leaves
`C(a + i, a)` choices before it and `C(b + j, b)` after it.

Weighting the summands by a rising factorial `(k + r)⁽ᵐ⁾` of the position of the marked object
gives again a single binomial coefficient, `r⁽ᵐ⁾ * C(N + m, K + m)`; these are the rising
factorial moments of the negative hypergeometric law.

The partial-sum complement identity partitions subsets according to the position of their `r`th
element. Its recurrence follows from Pascal's identity, and the initial value is Mathlib's
`Nat.add_choose_eq`.

Weighting a binomial antidiagonal sum by its first index lowers its order by one. This identity
applies to sums in any additive commutative monoid, including coefficient sums for formal fields.
The top term of a binomially weighted sum `∑_{i ≤ n} (n choose i) fᵢ`, such as a Leibniz sum, has
coefficient one, so it splits off as `fₙ`.

For `a + b = 1` the truncated negative binomial sums
`aᵐ * ∑_{k < n} C(m + k - 1, k) bᵏ` and `bⁿ * ∑_{k < m} C(n + k - 1, k) aᵏ` add up to `1`: in
independent trials with success probability `a`, either the `m`th success comes before the `n`th
failure, or the other way around.

## Main results

* `Nat.sum_antidiagonal_choose_add_mul_choose_add`: the upper-index Vandermonde convolution.
* `Nat.sum_antidiagonal_snd_add_choose`: summing `(r + m).choose (k + m)` over the second
  coordinate of the antidiagonal of `N` gives `(N + (m + 1)).choose (k + (m + 1))`.
* `Nat.sum_range_ascFactorial_mul_choose_mul_choose`: its version weighted by a rising factorial,
  `∑_{k ≤ N - K} (k + r)⁽ᵐ⁾ * C(k + r - 1, k) * C(N - r - k, K - r) = r⁽ᵐ⁾ * C(N + m, K + m)`
  for `r ≤ K ≤ N`.
* `Nat.sum_range_choose_mul_choose_add_sum_range_choose_mul_choose`: for `r ≤ K` and `k + r ≤ N`,
  the complementary partial sums, distinguished for `r ≥ 1` by whether the `r`th element lies among
  the first `k + r` positions.
* `Finset.sum_range_succ_choose_nsmul`: splitting the top term off a binomially weighted sum,
  `∑_{i ≤ n} (n choose i) fᵢ = ∑_{i < n} (n choose i) fᵢ + fₙ`.
* `Finset.sum_range_choose_mul_choose_nsmul_pow`: the binomial expansion around `1`,
  `∑_{i ≤ k} (k choose i) (i choose n) tⁱ⁻ⁿ = (k choose n) (1 + t)ᵏ⁻ⁿ` in any semiring.
* `Finset.sum_antidiagonal_choose_mul_pow`: the reindexing `l = k - t` of
  `∑_{l + r = k + n} C(k, l) aˡ C(e, r)` as `∑_{t ≤ k + e} C(k, t) C(e, t + n) a^(k - t)`.
* `Finset.pow_mul_sum_range_choose_mul_pow_add_pow_mul_sum_range_choose_mul_pow`: the
  Chaundy–Bullard identity
  `aᵐ * ∑_{k < n} C(m + k - 1, k) bᵏ + bⁿ * ∑_{k < m} C(n + k - 1, k) aᵏ = 1` for `a + b = 1`.
* `Nat.sum_range_sub_add_choose`: the hockey-stick identity summed downwards,
  `∑_{i ≤ N} C(N - i + k, k) = C(N + (k + 1), k + 1)`.
* `Nat.one_add_mul_sum_range_add_choose_le`: the hockey-stick majorant bound
  `1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤ (n + 1) * (n + 1 + m).choose m`.
* `Nat.sum_range_add_one_eq_choose_two`: Gauss's sum in binomial form,
  `∑ j ∈ range n, (j + 1) = (n + 1).choose 2`.
* `Nat.sum_range_sub_le_choose_two`: the truncated sum bound
  `∑ j ∈ range n, (m - j) ≤ (m + 1).choose 2` for any number `n` of terms.
* `Int.sum_range_neg_one_pow_mul_choose_sub`: the partial alternating sum read from its last term,
  `∑_{i < k} (-1)ⁱ (n choose k - i - 1) = (n - 1 choose k - 1)` for `n, k ≥ 1`.
* `Nat.sum_range_choose_right`: the hockey-stick identity over an initial segment,
  `∑ j ∈ range n, j.choose k = n.choose (k + 1)`.
* `Nat.sum_Icc_choose_nsmul_add_reflect`: pairing the indices `k` and `n + 1 - k`,
  `∑_{k = 1}^n C(n, k) (fₖ + fₙ₊₁₋ₖ) = ∑_{k = 1}^n C(n + 1, k) fₖ`.
* `Nat.sum_range_sub_two_mul_mul_choose`: the telescoping sum
  `∑_{j < N} (m - 2 * j) * C(m, j) = N * C(m, N)` for `2 * N ≤ m + 2`.
* `Commute.sum_range_add_choose_mul_pow_mul_add_pow`: a truncated binomial expansion in powers of
  `x + y` for commuting `x` and `y`,
  `∑_{k ≤ n} C(m + k, k) xᵏ (x + y)ⁿ⁻ᵏ = ∑_{i ≤ n} C(m + n + 1, i) xⁱ yⁿ⁻ⁱ`.
* `Nat.sum_range_add_choose_mul_pow_mul_two_mul_pow`: its case `x = y`, `m = n`,
  `∑_{k ≤ n} C(n + k, k) yᵏ (2y)ⁿ⁻ᵏ = (4y)ⁿ`.
* `Nat.sum_range_one_div_factorial_mul_factorial`: `∑ j ≤ N, 1 / (j! (N - j)!) = 2 ^ N / N!` in a
  division semiring of characteristic zero.
* `Nat.sum_Icc_factorial_div_mul_pow_mul_pow`: the derivative of the binomial theorem,
  `∑_{i = 1}^N N! / ((i - 1)! (N - i)!) xⁱ⁻¹ yᴺ⁻ⁱ = N (x + y)ᴺ⁻¹`, in a semifield of characteristic
  zero.
* `Nat.one_sub_pow_mul_sum_range_pow_mul_choose` gives a closed form for the truncated
  negative binomial series without division.
* `Nat.sum_range_two_pow_mul_choose` evaluates the sparse-grid dimension sum
  `∑_{i < n} 2^i C(e + i, e)` in a commutative ring.

## References

* H.-J. Bungartz, M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269, §3, Lemma 3.6,
  (3.62), p. 173.
* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  Section 5.1, equation (5.26).
* T. H. Koornwinder, M. J. Schlosser, *On an identity by Chaundy and Bullard. I*, Indag. Math.
  (N.S.) 19 (2008), 239–261.
-/

public section

open Finset

namespace Finset

/-- Weighting a binomial antidiagonal sum by its first index lowers its order by one. -/
theorem sum_antidiagonal_choose_succ_nsmul_nsmul {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ ij ∈ antidiagonal (N + 1), (N + 1).choose ij.1 • ij.1 • f ij.1 ij.2 =
      (N + 1) • ∑ ij ∈ antidiagonal N, N.choose ij.1 • f (ij.1 + 1) ij.2 := by
  rw [Nat.sum_antidiagonal_succ]
  simp only [zero_smul, smul_zero, zero_add]
  simp_rw [← mul_smul, ← Nat.add_one_mul_choose_eq, mul_smul]
  rw [smul_sum]

/-- The top term of a binomially weighted sum has coefficient `n choose n = 1`:
`∑_{i ≤ n} (n choose i) fᵢ = ∑_{i < n} (n choose i) fᵢ + fₙ`. -/
theorem sum_range_succ_choose_nsmul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (n + 1), n.choose i • f i = ∑ i ∈ range n, n.choose i • f i + f n := by
  rw [sum_range_succ, Nat.choose_self, one_smul]

/-- **Binomial expansion around `1`:** `∑_{i ≤ k} (k choose i) (i choose n) tⁱ⁻ⁿ` is
`(k choose n) (1 + t)ᵏ⁻ⁿ`, the `n`-th Taylor coefficient of `(1 + t)ᵏ` with respect to `t`. -/
theorem sum_range_choose_mul_choose_nsmul_pow {R : Type*} [Semiring R] (t : R) (k n : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i * i.choose n) • t ^ (i - n) =
      k.choose n • (1 + t) ^ (k - n) := by
  rcases lt_or_ge k n with hkn | hnk
  · rw [Nat.choose_eq_zero_of_lt hkn, zero_smul]
    exact sum_eq_zero fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt ((mem_range_succ_iff.mp hi).trans_lt hkn)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  -- Only the indices `n + j` contribute, and `(n + d choose n + j) (n + j choose n)` is
  -- `(n + d choose n) (d choose j)`, so the sum is `(n + d choose n)` times the binomial expansion
  -- of `(1 + t) ^ d`.
  rw [show n + d + 1 = n + (d + 1) by omega, sum_range_add, sum_eq_zero fun i hi ↦ by
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)], zero_add, Nat.add_sub_cancel_left,
    add_comm 1 t, (Commute.one_right t).add_pow, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.choose_mul (by omega)]
  simp [mul_smul, nsmul_eq_mul, Nat.cast_comm]

/-- Reindexing `l = k - t` of the binomially weighted antidiagonal sum
`∑_{l + r = k + n} C(k, l) aˡ C(e, r) = ∑_{t ≤ k + e} C(k, t) C(e, t + n) a^(k - t)`, in any
semiring. -/
theorem sum_antidiagonal_choose_mul_pow {R : Type*} [Semiring R] (k n e : ℕ) (a : R) :
    ∑ lr ∈ antidiagonal (k + n), (k.choose lr.1 : R) * a ^ lr.1 * (e.choose lr.2 : R) =
      ∑ t ∈ range (k + e + 1), (k.choose t * e.choose (t + n) : ℕ) * a ^ (k - t) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + n + 1)) fun l _ hl ↦ by
      rw [mem_range, not_lt] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul],
    ← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ k + e + 1)) fun t _ ht ↦ by
      rw [mem_range, not_lt] at ht
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero, zero_mul],
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht ↦ ?_
  have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 ht)
  -- the index of `e.choose` after reflection, a truncated subtraction that needs `t ≤ k`
  have hidx : k + n - (k - t) = t + n := by omega
  rw [Nat.add_sub_cancel, hidx,
    Nat.choose_symm ht, Nat.cast_mul, mul_assoc, mul_assoc, Nat.cast_comm (e.choose (t + n))]

/-- The geometric sum for `a + b = 1`. The elements `a` and `b` need not commute, so this is not a
case of `Commute.geom_sum₂_mul_add`. -/
private theorem mul_sum_range_pow_add_pow {R : Type*} [Semiring R] {a b : R} (hab : a + b = 1)
    (n : ℕ) : a * ∑ k ∈ range n, b ^ k + b ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, add_assoc, pow_succ', ← add_mul, hab, one_mul, ih]

/-- If `a + b = 1`, then `b` can be moved past `aᵐ` in front of a combination of powers of `b`, in
the presence of a summand `aᵐ`. -/
private theorem pow_add_pow_mul_mul_sum {R : Type*} [Semiring R] {a b : R} (hab : a + b = 1)
    (m n : ℕ) (f : ℕ → ℕ) :
    a ^ m + a ^ m * (b * ∑ k ∈ range n, (f k : R) * b ^ k) =
      a ^ m + b * (a ^ m * ∑ k ∈ range n, (f k : R) * b ^ k) := by
  have h1 : a + a * b = a + b * a := by
    have h2 : a * a + a * b = a * a + b * a := by rw [← mul_add, ← add_mul, hab, one_mul, mul_one]
    calc a + a * b = a * (a + b) + a * b := by rw [hab, mul_one]
      _ = (a * a + a * b) + a * b := by rw [mul_add]
      _ = (a * a + a * b) + b * a := by rw [h2, add_right_comm, h2]
      _ = a + b * a := by rw [← mul_add, hab, mul_one]
  have hm : a ^ m + a ^ m * b = a ^ m + b * a ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, ← mul_add, h1, mul_add, ← mul_assoc, ← add_mul, ih, add_mul,
        mul_assoc]
  -- the elements `w` for which `aᵐ + aᵐ b w = aᵐ + b aᵐ w` are closed under addition
  let S : AddSubmonoid R :=
    { carrier := {w | a ^ m + a ^ m * (b * w) = a ^ m + b * (a ^ m * w)}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw ↦ by
        simp only [Set.mem_ofPred_eq, mul_add] at hv hw ⊢
        rw [← add_assoc, hv, add_right_comm, hw, add_right_comm, add_assoc] }
  have hS (w : R) : w ∈ S ↔ a ^ m + a ^ m * (b * w) = a ^ m + b * (a ^ m * w) := Iff.rfl
  -- `aᵐ` has the summand `aᵐ bᵏ`, because `1` has the summand `bᵏ`
  have hpow (k : ℕ) : b ^ k ∈ S := by
    have h : a ^ m = a ^ m * (a * ∑ i ∈ range k, b ^ i) + a ^ m * b ^ k := by
      rw [← mul_add, mul_sum_range_pow_add_pow hab, mul_one]
    rw [hS]
    have hk := congrArg (· * b ^ k) hm
    simp only [add_mul, mul_assoc] at hk
    calc a ^ m + a ^ m * (b * b ^ k)
        = a ^ m * (a * ∑ i ∈ range k, b ^ i) + (a ^ m * b ^ k + a ^ m * (b * b ^ k)) := by
          rw [← add_assoc, ← h]
      _ = a ^ m + b * (a ^ m * b ^ k) := by rw [hk, ← add_assoc, ← h]
  refine (hS _).1 (S.sum_mem fun k _ ↦ ?_)
  simpa only [nsmul_eq_mul] using S.nsmul_mem (hpow k) (f k)

/-- Splitting the first trial off a truncated negative binomial sum. -/
private theorem pow_succ_mul_sum_range_add_choose_mul_pow {R : Type*} [Semiring R] {a b : R}
    (hab : a + b = 1) (m n : ℕ) :
    a ^ (m + 2) * ∑ k ∈ range (n + 2), ((m + 1 + k).choose k : R) * b ^ k =
      a * (a ^ (m + 1) * ∑ k ∈ range (n + 2), ((m + k).choose k : R) * b ^ k) +
        b * (a ^ (m + 2) * ∑ k ∈ range (n + 1), ((m + 1 + k).choose k : R) * b ^ k) := by
  have h (k : ℕ) : ((m + 1 + (k + 1)).choose (k + 1) : R) =
      (m + 1 + k).choose k + (m + (k + 1)).choose (k + 1) := by
    rw [← Nat.cast_add, show m + 1 + (k + 1) = m + 1 + k + 1 by omega, Nat.choose_succ_succ,
      show m + 1 + k = m + (k + 1) by omega]
  have hb : ∑ k ∈ range (n + 1), ((m + 1 + k).choose k : R) * b ^ (k + 1) =
      b * ∑ k ∈ range (n + 1), ((m + 1 + k).choose k : R) * b ^ k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [pow_succ', ← mul_assoc, ← mul_assoc, Nat.cast_comm]
  have hswap := pow_add_pow_mul_mul_sum hab (m + 2) (n + 1) fun k ↦ (m + 1 + k).choose k
  rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 1), ← mul_assoc a, ← pow_succ']
  simp only [h, add_mul, sum_add_distrib, hb, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, mul_add]
  rw [add_comm _ (a ^ (m + 2)), add_comm (a ^ (m + 2) * (b * _)), add_left_comm, hswap, add_assoc]

/-- **The Chaundy–Bullard identity.** If `a + b = 1` in a semiring, then
`aᵐ * ∑_{k < n} C(m + k - 1, k) bᵏ + bⁿ * ∑_{k < m} C(n + k - 1, k) aᵏ = 1`, unless
`m = n = 0`. The elements `a` and `b` need not commute. -/
theorem pow_mul_sum_range_choose_mul_pow_add_pow_mul_sum_range_choose_mul_pow {R : Type*}
    [Semiring R] {a b : R} (hab : a + b = 1) {m n : ℕ} (h : 0 < m ∨ 0 < n) :
    a ^ m * ∑ k ∈ range n, ((m + k - 1).choose k : R) * b ^ k +
      b ^ n * ∑ k ∈ range m, ((n + k - 1).choose k : R) * a ^ k = 1 := by
  -- In the boundary cases only the term `k = 0` of one of the sums survives.
  have h0 (c : R) (n : ℕ) (hn : 0 < n) :
      ∑ k ∈ range n, ((0 + k - 1).choose k : R) * c ^ k = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
    simp [sum_range_succ', Nat.choose_succ_self]
  rcases m with _ | m
  · simpa using h0 b n (by omega)
  rcases n with _ | n
  · simpa using h0 a (m + 1) (by omega)
  have hs (i k : ℕ) : i + 1 + k - 1 = i + k := by omega
  simp only [hs]
  clear h
  have hba : b + a = 1 := by rwa [add_comm]
  induction m generalizing n with
  | zero => simpa using mul_sum_range_pow_add_pow hab (n + 1)
  | succ m ihm =>
    induction n with
    | zero =>
      rw [add_comm]
      simpa using mul_sum_range_pow_add_pow hba (m + 2)
    | succ n ihn =>
      rw [pow_succ_mul_sum_range_add_choose_mul_pow hab,
        pow_succ_mul_sum_range_add_choose_mul_pow hba, add_comm (b * _), add_add_add_comm,
        ← mul_add, ← mul_add, ihm, ihn, mul_one, mul_one, hab]

end Finset

namespace Nat

/-- **Gauss's sum in binomial form:** `∑_{j < n} (j + 1) = (n + 1).choose 2`. -/
theorem sum_range_add_one_eq_choose_two (n : ℕ) :
    ∑ j ∈ range n, (j + 1) = (n + 1).choose 2 := by
  rw [choose_two_right, ← sum_range_id, sum_range_succ']
  simp

/-- The sum `m + (m - 1) + ⋯` with any number of terms, truncated at `0`, is at most
`m (m + 1) / 2`. -/
theorem sum_range_sub_le_choose_two (n m : ℕ) :
    ∑ j ∈ range n, (m - j) ≤ (m + 1).choose 2 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    cases m with
    | zero => simp
    | succ m =>
      rw [choose_succ_succ' (m + 1) 1, choose_one_right, Nat.add_comm]
      simpa using ih m

/-- **The hockey-stick identity over an initial segment**: `∑_{j < n} C(j, k) = C(n, k + 1)`.
Mathlib's `Nat.sum_Icc_choose` sums over `k ≤ j ≤ n` instead. -/
theorem sum_range_choose_right (n k : ℕ) :
    ∑ j ∈ range n, j.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, choose_succ_succ', add_comm]

/-- The terms of degree at most `n` in `x` of the binomial expansion of `(x + y) ^ (m + n + 1)`,
divided by `y ^ (m + 1)`, expanded in powers of `x + y`, for commuting `x` and `y`:
`∑_{k ≤ n} C(m + k, k) xᵏ (x + y)ⁿ⁻ᵏ = ∑_{i ≤ n} C(m + n + 1, i) xⁱ yⁿ⁻ⁱ`.
For `x = y = 1` the left side is the sum of the `C(m + k, k)` weighted by `2 ^ (n - k)`, and the
right side is a partial row sum of Pascal's triangle. -/
theorem _root_.Commute.sum_range_add_choose_mul_pow_mul_add_pow {R : Type*} [Semiring R] {x y : R}
    (hxy : Commute x y) (m n : ℕ) :
    ∑ k ∈ range (n + 1), ((m + k).choose k : R) * x ^ k * (x + y) ^ (n - k) =
      ∑ i ∈ range (n + 1), ((m + n + 1).choose i : R) * x ^ i * y ^ (n - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- raising the exponent of the second factor multiplies the sum over `k ≤ n` by its base
    have h (c : ℕ → R) (z : R) : ∑ k ∈ range (n + 1), c k * x ^ k * z ^ (n + 1 - k) =
        (∑ k ∈ range (n + 1), c k * x ^ k * z ^ (n - k)) * z := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_comm (mem_range_succ_iff.1 hk), pow_succ, mul_assoc _ _ z]
    -- Pascal's rule for row `m + n + 2`
    have hrow : ∑ i ∈ range (n + 2), ((m + n + 1 + 1).choose i : R) * x ^ i * y ^ (n + 1 - i) =
        (∑ i ∈ range (n + 1), ((m + n + 1).choose i : R) * x ^ i * y ^ (n - i)) * x +
          ∑ i ∈ range (n + 2), ((m + n + 1).choose i : R) * x ^ i * y ^ (n + 1 - i) := by
      rw [sum_range_succ', sum_range_succ' _ (n + 1), sum_mul, ← add_assoc, ← sum_add_distrib]
      simp only [choose_succ_succ', choose_zero_right, Nat.add_sub_add_right, cast_add]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [add_mul, pow_succ, mul_assoc, ← (hxy.pow_right (n - i)).eq]
    -- split off the last term on both sides and apply the induction hypothesis to the rest
    rw [sum_range_succ, h, ih, ← add_assoc m n 1, hrow, sum_range_succ _ (n + 1), h]
    simp only [Nat.sub_self, mul_add, pow_zero, add_assoc]

/-- The expansion `∑_{k ≤ n} C(n + k, k) yᵏ (2y)ⁿ⁻ᵏ = (4y)ⁿ`. For `y = 1` it is
`∑_{k ≤ n} C(n + k, k) 2ⁿ⁻ᵏ = 4ⁿ`. -/
theorem sum_range_add_choose_mul_pow_mul_two_mul_pow {R : Type*} [Semiring R] (n : ℕ) (y : R) :
    ∑ k ∈ range (n + 1), ((n + k).choose k : R) * y ^ k * (2 * y) ^ (n - k) = (4 * y) ^ n := by
  have hchoose : ∑ i ∈ range (n + 1), ((n + n + 1).choose i : R) = 4 ^ n := by
    rw [← two_mul]
    simpa using congrArg (Nat.cast (R := R)) (sum_range_choose_halfway n)
  rw [two_mul, (Commute.refl y).sum_range_add_choose_mul_pow_mul_add_pow,
    (Commute.ofNat_left 4 y).mul_pow, ← hchoose, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]

/-- The partial sums of `(m - 2 * j) * C(m, j)` telescope: for `2 * N ≤ m + 2`,
`∑_{j < N} (m - 2 * j) * C(m, j) = N * C(m, N)`. -/
theorem sum_range_sub_two_mul_mul_choose {m N : ℕ} (hN : 2 * N ≤ m + 2) :
    ∑ j ∈ range N, (m - 2 * j) * m.choose j = N * m.choose N := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- `N * C(m, N) + (m - 2 * N) * C(m, N) = (m - N) * C(m, N) = (N + 1) * C(m, N + 1)`.
    have h := choose_succ_right_eq m N
    rw [show m - N = N + (m - 2 * N) by omega, mul_add] at h
    rw [sum_range_succ, ih (by omega)]
    linarith

/-- **Upper-index Vandermonde convolution:**
`∑_{i + j = n} C(a + i, a) * C(b + j, b) = C(a + b + 1 + n, a + b + 1)`.

For `b = 0` this is the hockey-stick identity `Finset.sum_antidiagonal_choose_add`. -/
theorem sum_antidiagonal_choose_add_mul_choose_add (a b n : ℕ) :
    ∑ ij ∈ antidiagonal n, (a + ij.1).choose a * (b + ij.2).choose b =
      (a + b + 1 + n).choose (a + b + 1) := by
  -- Compare the `n`th coefficients of `(∑ Xᵏ) ^ (a + b + 2) = (∑ Xᵏ) ^ (a + 1) * (∑ Xᵏ) ^ (b + 1)`.
  have h := congrArg (PowerSeries.coeff (R := ℤ) n)
    (pow_add (PowerSeries.mk 1 : PowerSeries ℤ) (a + 1) (b + 1))
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_mk] at h
  exact_mod_cast h.symm

/-- **Upper-index Vandermonde convolution weighted by a rising factorial:** for `r ≤ K ≤ N`,
`∑_{k ≤ N - K} (k + r)⁽ᵐ⁾ * C(k + r - 1, k) * C(N - r - k, K - r) = r⁽ᵐ⁾ * C(N + m, K + m)`,
where `n⁽ᵐ⁾` is the rising factorial `n.ascFactorial m`.

For `m = 0` it is the normalization `∑ₖ C(k + r - 1, k) * C(N - r - k, K - r) = C(N, K)` of the
negative hypergeometric law. The hypotheses are needed because natural subtraction is
totalized: for instance, without `r ≤ K`, the case `N = 1`, `K = 0`, `r = 1`, `m = 0` has
left-hand side `2` and right-hand side `1`. -/
theorem sum_range_ascFactorial_mul_choose_mul_choose {N K r : ℕ} (hr : r ≤ K) (hK : K ≤ N)
    (m : ℕ) :
    ∑ k ∈ Finset.range (N - K + 1),
        (k + r).ascFactorial m * ((k + r - 1).choose k * (N - r - k).choose (K - r)) =
      r.ascFactorial m * (N + m).choose (K + m) := by
  have hterm : ∀ k ∈ Finset.range (N - K + 1),
      (k + r).ascFactorial m * ((k + r - 1).choose k * (N - r - k).choose (K - r)) =
        r.ascFactorial m * ((k + r + m - 1).choose k * (N - r - k).choose (K - r)) := by
    intro k _
    have h := add_ascFactorial_mul_multichoose r m k
    rw [multichoose_eq, multichoose_eq] at h
    rw [← mul_assoc, ← mul_assoc, add_comm k r, h,
      show r + k + m - 1 = r + m + k - 1 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rcases eq_zero_or_pos (r + m) with hrm | hrm
  · -- With `r = m = 0`, only the term `k = 0` survives.
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ m = 0 := by omega
    rw [Finset.sum_range_succ']
    simp [choose_succ_self]
  · -- Otherwise this is the upper-index Vandermonde convolution with lower indices
    -- `r + m - 1` and `K - r`.
    have h := sum_antidiagonal_choose_add_mul_choose_add (r + m - 1) (K - r) (N - K)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (r + m - 1 + i).choose (r + m - 1) * (K - r + j).choose (K - r))] at h
    rw [show N + m = r + m - 1 + (K - r) + 1 + (N - K) by omega,
      show K + m = r + m - 1 + (K - r) + 1 by omega, ← h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k ≤ N - K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show k + r + m - 1 = r + m - 1 + k by omega, choose_symm_add,
      show N - r - k = K - r + (N - K - k) by omega]

/-- For `r < K`, moving one element from the second population to the first in a partial Vandermonde
sum changes it by the boundary term at the cutoff `r`. -/
theorem sum_range_choose_mul_choose_succ (m n K r : ℕ) (hr : r < K) :
    (∑ j ∈ range (r + 1), (m + 1).choose j * n.choose (K - j)) +
        m.choose r * n.choose (K - (r + 1)) =
      ∑ j ∈ range (r + 1), m.choose j * (n + 1).choose (K - j) := by
  induction r with
  | zero =>
    simp only [zero_add, sum_range_one, choose_zero_right, one_mul, Nat.sub_zero]
    rw [choose_succ_left _ _ (by omega)]
    omega
  | succ r ih =>
    have ih := ih (by omega)
    rw [sum_range_succ _ (r + 1),
      sum_range_succ (fun j ↦ m.choose j * (n + 1).choose (K - j)) (r + 1),
      choose_succ_succ']
    rw [choose_succ_left n (K - (r + 1)) (by omega)]
    have heq : K - (r + 1) - 1 = K - (r + 1 + 1) := by omega
    rw [heq]
    nlinarith

/-- For `r ≤ K` and `k + r ≤ N`, a partial upper-index Vandermonde sum and its complementary lower
tail add to the full binomial coefficient `C(N, K)`. For `r ≥ 1` this partitions the `K`-element
subsets by whether their `r`th element occurs among the first `k + r` positions. For `r = 0` the
second sum is empty and all terms of the first sum with `i ≠ 0` vanish; the term `i = 0` is
`C(N, K)`. -/
theorem sum_range_choose_mul_choose_add_sum_range_choose_mul_choose
    {N K r k : ℕ} (hrK : r ≤ K) (hk : k + r ≤ N) :
    (∑ i ∈ range (k + 1), (i + r - 1).choose i * (N - r - i).choose (K - r)) +
        (∑ j ∈ range r, (k + r).choose j * (N - k - r).choose (K - j)) =
      N.choose K := by
  rcases eq_zero_or_pos r with rfl | hr
  · -- Only the term `i = 0` of the first sum is nonzero, and the second sum is empty.
    simp [sum_range_succ', choose_succ_self]
  induction k with
  | zero =>
    have hsum := add_choose_eq r (N - r) K
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ r.choose i * (N - r).choose j)] at hsum
    have htruncate :
        (∑ j ∈ range (K + 1), r.choose j * (N - r).choose (K - j)) =
          ∑ j ∈ range (r + 1), r.choose j * (N - r).choose (K - j) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [choose_eq_zero_of_lt (by omega : r < j)]
    rw [htruncate, sum_range_succ] at hsum
    simp only [sum_range_one, zero_add, choose_zero_right, one_mul, Nat.sub_zero,
      choose_self] at *
    rw [add_sub_of_le (by omega : r ≤ N)] at hsum
    omega
  | succ k ih =>
    have ih := ih (by omega)
    have hstep := sum_range_choose_mul_choose_succ (k + r) (N - (k + 1) - r) K
      (r - 1) (by omega)
    have heq : r - 1 + 1 = r := by omega
    have hn : N - (k + 1) - r + 1 = N - k - r := by omega
    rw [heq, hn, (choose_symm (by omega : r - 1 ≤ k + r)).symm] at hstep
    have hi : k + r - (r - 1) = k + 1 := by omega
    rw [hi] at hstep
    rw [sum_range_succ]
    have hm : k + 1 + r - 1 = k + r := by omega
    have hsub : N - r - (k + 1) = N - (k + 1) - r := by omega
    rw [hm, hsub]
    have hadd : k + 1 + r = k + r + 1 := by omega
    rw [hadd]
    omega

/-- Summing `(r + m).choose (k + m)` over the second coordinate of the antidiagonal of `N` raises
both binomial indices by one. -/
theorem sum_antidiagonal_snd_add_choose (N k m : ℕ) :
    ∑ r ∈ antidiagonal N, (r.2 + m).choose (k + m) = (N + (m + 1)).choose (k + (m + 1)) := by
  rw [← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    ∑ r ∈ range (N + 1), (r + m).choose (k + m) =
        ∑ r ∈ Icc m (N + m), r.choose (k + m) := by
      convert! (sum_map (range (N + 1)) (addRightEmbedding m)
        (fun r ↦ r.choose (k + m))).symm using 2
      rw [range_eq_Ico, map_add_right_Ico, zero_add, add_right_comm,
        Ico_add_one_right_eq_Icc]
    _ = ∑ r ∈ Icc (k + m) (N + m), r.choose (k + m) := by
      symm
      apply sum_subset (by intro r hr; simp only [mem_Icc] at *; omega)
      intro r hr hnot
      apply choose_eq_zero_of_lt
      simp only [mem_Icc] at *
      omega
    _ = (N + (m + 1)).choose (k + (m + 1)) := by
      simpa only [add_assoc] using sum_Icc_choose (N + m) (k + m)

/-- **The hockey-stick identity summed downwards**:
`∑_{i ≤ N} C(N - i + k, k) = C(N + (k + 1), k + 1)`. This is Mathlib's `Nat.sum_range_add_choose`
with the order of summation reversed, the form in which iterated backward differences are summed. -/
theorem sum_range_sub_add_choose (N k : ℕ) :
    ∑ i ∈ range (N + 1), (N - i + k).choose k = (N + (k + 1)).choose (k + 1) := by
  simpa [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    sum_antidiagonal_snd_add_choose N 0 k

/-- Majorant bound from the hockey-stick identity `Nat.sum_range_add_choose` and absorption
`Nat.choose_succ_right_eq`:
`1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤ (n + 1) * (n + 1 + m).choose m`. -/
theorem one_add_mul_sum_range_add_choose_le (n m : ℕ) :
    1 + m * ∑ k ∈ range (n + 1), (k + m).choose m ≤
      (n + 1) * (n + 1 + m).choose m := by
  rw [sum_range_add_choose n m]
  have h1 : 1 ≤ (n + m + 1).choose (m + 1) := choose_pos (by omega)
  have h2 : (n + m + 1).choose (m + 1) * (m + 1) = (n + 1) * (n + 1 + m).choose m := by
    rw [choose_succ_right_eq (n + m + 1) m, Nat.add_right_comm n m 1,
      Nat.add_sub_cancel, Nat.mul_comm]
  calc
    1 + m * (n + m + 1).choose (m + 1)
        ≤ (n + m + 1).choose (m + 1) + m * (n + m + 1).choose (m + 1) :=
          Nat.add_le_add_right h1 _
    _ = (n + m + 1).choose (m + 1) * (m + 1) := by ring
    _ = (n + 1) * (n + 1 + m).choose m := h2

/-- In a division semiring of characteristic zero, the reciprocals `1 / (j! (N - j)!)` add up to
`2 ^ N / N!`: this is the binomial identity `∑ j ≤ N, N.choose j = 2 ^ N` divided by `N!`. -/
theorem sum_range_one_div_factorial_mul_factorial {K : Type*} [DivisionSemiring K] [CharZero K]
    (N : ℕ) : ∑ j ∈ range (N + 1), 1 / ((j ! : K) * (N - j)!) = 2 ^ N / N ! := by
  have h2 : (2 : K) ^ N = ∑ j ∈ range (N + 1), (N.choose j : K) := by
    exact_mod_cast (Nat.sum_range_choose N).symm
  rw [eq_div_iff (Nat.cast_ne_zero.2 N.factorial_ne_zero), sum_mul, h2]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hx : (j ! : K) * (N - j)! ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero)
    (Nat.cast_ne_zero.2 (N - j).factorial_ne_zero)
  have hN : (N ! : K) = (j ! : K) * (N - j)! * N.choose j := by
    have h : N ! = j ! * (N - j)! * N.choose j := by
      rw [← Nat.choose_mul_factorial_mul_factorial hjN]
      ring
    exact_mod_cast h
  rw [hN, one_div, inv_mul_cancel_left₀ hx]

/-- **The derivative of the binomial theorem** in factorial form: in a semifield of characteristic
zero, `∑_{i = 1}^N N! / ((i - 1)! (N - i)!) xⁱ⁻¹ yᴺ⁻ⁱ = N (x + y)ᴺ⁻¹`. For real `x` with `0 < x < 1`
and `y = 1 - x` the summands are the densities at `x` of the beta laws `Beta(i, N - i + 1)` of the
order statistics of `N` independent uniform observations on `(0, 1)`, which therefore sum to `N`. -/
theorem sum_Icc_factorial_div_mul_pow_mul_pow {K : Type*} [Semifield K] [CharZero K] (N : ℕ)
    (x y : K) :
    ∑ i ∈ Icc 1 N, (N ! : K) / ((i - 1)! * (N - i)!) * x ^ (i - 1) * y ^ (N - i) =
      N * (x + y) ^ (N - 1) := by
  rcases N with _ | n
  · simp
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right,
    add_tsub_cancel_right, add_pow, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [show 1 + k - 1 = k by omega, show n + 1 - (1 + k) = n - k by omega,
    Nat.cast_choose K hk', Nat.factorial_succ]
  push_cast
  field_simp

/-- For the truncated binomial sum `U(N) = ∑_{i ≤ e} C(N, i) (1 - x)^i x^(e - i)`,
Pascal's identity reduces `U(N) - x U(N + 1)` to its boundary term. -/
theorem sum_choose_mul_pow_sub_mul_sum_choose_succ {R : Type*} [CommRing R]
    (x : R) (N e : ℕ) :
    ∑ i ∈ range (e + 1), (N.choose i : R) * (1 - x) ^ i * x ^ (e - i) -
      x * ∑ i ∈ range (e + 1), ((N + 1).choose i : R) * (1 - x) ^ i * x ^ (e - i) =
        (1 - x) ^ (e + 1) * N.choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hs (M : ℕ) :
        ∑ i ∈ range (e + 1 + 1), (M.choose i : R) * (1 - x) ^ i * x ^ (e + 1 - i) =
          x * ∑ i ∈ range (e + 1), (M.choose i : R) * (1 - x) ^ i * x ^ (e - i) +
            (M.choose (e + 1) : R) * (1 - x) ^ (e + 1) := by
      simpa [smul_eq_mul, add_comm] using
        TauCeti.sum_range_succ_smul_pow_sub (fun i ↦ (M.choose i : R) * (1 - x) ^ i) x e
    rw [hs, hs, Nat.choose_succ_succ', Nat.cast_add]
    linear_combination x * ih

/-- Closed form for a truncated negative binomial series, valid even when `1 - x`
is not invertible. -/
theorem one_sub_pow_mul_sum_range_pow_mul_choose {R : Type*} [CommRing R] (x : R) (e n : ℕ) :
    (1 - x) ^ (e + 1) * ∑ i ∈ range n, x ^ i * ((e + i).choose e : R) =
      1 - x ^ n * ∑ i ∈ range (e + 1), ((n + e).choose i : R) * (1 - x) ^ i * x ^ (e - i) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, pow_zero, zero_add, one_mul]
    rw [sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).trans (mul_comm _ _),
      ← add_pow, sub_add_cancel, one_pow, sub_self]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.add_right_comm n 1 e, Nat.add_comm e n]
    linear_combination -(x ^ n) * sum_choose_mul_pow_sub_mul_sum_choose_succ x (n + e) e

/-- The sum `∑_{i < n} 2^i C(e + i, e)` in closed form:
`(-1)^(e + 1) + 2^n ∑_{i ≤ e} C(n + e, i) (-2)^(e - i)`, in any commutative ring. -/
theorem sum_range_two_pow_mul_choose {R : Type*} [CommRing R] (e n : ℕ) :
    (∑ i ∈ range n, 2 ^ i * (e + i).choose e : R) =
      (-1) ^ (e + 1) + 2 ^ n * ∑ i ∈ range (e + 1), ((n + e).choose i : R) * (-2) ^ (e - i) := by
  have h := one_sub_pow_mul_sum_range_pow_mul_choose (2 : R) e n
  rw [show (1 : R) - 2 = -1 by ring] at h
  have hsq (j : ℕ) : ((-1 : R) ^ j) ^ 2 = 1 := by
    rw [pow_right_comm, neg_one_sq, one_pow]
  have hs : ∑ i ∈ range (e + 1), ((n + e).choose i : R) * (-2) ^ (e - i) =
      -(-1) ^ (e + 1) *
        ∑ i ∈ range (e + 1), ((n + e).choose i : R) * (-1) ^ i * 2 ^ (e - i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [Nat.add_sub_cancel_left, pow_succ, pow_add, neg_pow]
    linear_combination -(((n + (i + k)).choose i : R) * (-1) ^ k * 2 ^ k) * hsq i
  rw [hs]
  linear_combination (-1 : R) ^ (e + 1) * h -
    (∑ i ∈ range n, 2 ^ i * (e + i).choose e : R) * hsq (e + 1)

/-- Pairing the indices `k` and `n + 1 - k` turns the binomial coefficients of `n` into those of
`n + 1`: `∑_{k = 1}^n C(n, k) (fₖ + fₙ₊₁₋ₖ) = ∑_{k = 1}^n C(n + 1, k) fₖ`. -/
theorem sum_Icc_choose_nsmul_add_reflect {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, n.choose k • (f k + f (n + 1 - k)) =
      ∑ k ∈ Icc 1 n, (n + 1).choose k • f k := by
  have hflip : ∑ k ∈ Icc 1 n, n.choose k • f (n + 1 - k) =
      ∑ k ∈ Icc 1 n, n.choose (k - 1) • f k := by
    have h := sum_Ico_reflect (fun k ↦ n.choose (k - 1) • f k) 1 (n + 1).le_succ
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Ico_add_one_right_eq_Icc] at h
    rw [← h]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_right_comm, Nat.add_sub_cancel, Nat.choose_symm (mem_Icc.1 hk).2]
  simp only [smul_add, sum_add_distrib, hflip]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hk).1
  rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_smul, add_comm]

end Nat

namespace Int

/-- **Partial alternating sums of binomial coefficients, read from the last term**:
`∑_{i < k} (-1)ⁱ (n choose k - i - 1) = (n - 1 choose k - 1)` for `n, k ≥ 1`. This is Mathlib's
`Int.alternating_sum_range_choose_eq_choose` with the order of summation reversed. -/
theorem sum_range_neg_one_pow_mul_choose_sub {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    ∑ i ∈ range k, (-1 : ℤ) ^ i * n.choose (k - (i + 1)) = (n - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  have h := congrArg ((-1 : ℤ) ^ k * ·)
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := k))
  simp only [mul_sum, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← h, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [show i + j + 1 - 1 - i = j by omega, show i + j + 1 - (j + 1) = i by omega,
    show i + j + i = 2 * i + j by ring, pow_add, pow_mul]
  simp

end Int
