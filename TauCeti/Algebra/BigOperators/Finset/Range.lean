/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Range reindexing for finite sums

Generic identities for sums indexed by `Finset.range` and `Finset.Ioo`. These are used by
coderivation/Taylor expansions, which reindex a cut-and-collapse double sum over a triangle to a
square and enlarge a vanishing-off-the-block range, and by divided-power exponential calculations,
which reindex a sum over antidiagonals to a rectangle. The same reindexing multiplies sums
`∑_{i < k} eⁱ uᵢ` in a parameter with `eᵏ = 0` like truncated power series, as needed for
`e`-adic expansions. Reindexing a sum over a finite subset of a
linear order by the rank of each element turns the recurrences of Catalan-type enumerations, such
as those of noncrossing partitions, into sums over `Finset.range`. Iterating a first-order
recurrence `aₖ t(k + 1) = bₖ t(k)` over `range m` relates `t(n + m)` to `t(n)` through the
products of the coefficients, as for Catalan numbers and hypergeometric terms. Splitting a sum
weighted by the powers of a square root of `-1` into its even and odd terms separates the cosine
and sine parts of Hankel's expansions of Bessel functions.

## Main results

* `Finset.sum_range_sq_sub_eq`: the telescoping-square identity for successive differences.
* `Finset.sum_range_sum_range_sub`: the double sum of the mixed second differences of a function
  on `ℕ × ℕ` over a rectangle is the alternating sum of its values at the four corners.
* `TauCeti.map_prod_iterate_div`, `TauCeti.map_sum_iterate_sub`: telescope the product or sum
  of the first `n` iterates of an endomorphism.
* `TauCeti.prod_range_iterate_div_eq_one_of_iterate_eq`,
  `TauCeti.sum_range_iterate_sub_eq_zero_of_iterate_eq`: the orbit product of `x / f x` (or sum of
  `x - f x`) over `range n` is trivial when `f^[n] x = x`.
* `Finset.prod_range_ite_even`, `Finset.sum_range_ite_even`: keeping only the even-indexed factors
  among the first `N` gives the first `(N + 1) / 2` values `g k` at the halved indices.
* `Finset.prod_range_succ_eq_prod_two_mul`, `Finset.sum_range_succ_eq_sum_two_mul`: a product
  over `range (n + 1)` whose odd-index factors are trivial is the product of the factors at the
  even indices `2k`, `k ≤ n / 2`.
* `Finset.prod_range_mul_ite_dvd`, `Finset.sum_range_mul_ite_dvd`: a product or sum over
  `range (n * q)` supported on the multiples of `n` is the one over the quotients `j < q`.
* `sum_Ioo_eq_sum_range`: a sum over `Ioo 0 n` equals the sum over `range n` when the summand at
  `0` vanishes.
* `Finset.sum_range_weighted_diag_flip` and `Finset.sum_range_weighted_diag_flip_of_eq_zero`:
  reindex two ranges by the weights of a common inner index.
* `Finset.sum_smul_mul_sum_smul_of_mul_eq_sum`: turn coefficient-one normal ordering into a
  factorization of finite generating sums.
* `sum_range_triangle`: summing over pairs `(c, p - c)` with `c ≤ p < K` equals the square
  `range K × range K` when the family vanishes off the triangle.
* `Finset.sum_range_sum_range_tsub_eq_sum_ite`: the two orderings of a sum over the triples
  `k + i + j = r`, as in the collection of the terms of a product of two expansions with a third
  index.
* `Finset.sum_range_succ_sum_range_succ_comm`: exchange the order of a double sum over the
  triangle `k ≤ s ≤ n`, writing the outer index as `s = k + j`.
* `Finset.sum_range_succ_sum_range_succ_sum_range_succ_sum_range_succ_comm`: the same exchange in
  two pairs of indices at once.
* `sum_range_add_antidiagonal_of_support`: a sum over antidiagonals below `k + l` equals
  the rectangle `range k × range l` when the summand vanishes outside that rectangle.
* `sum_range_triangle_two_mul_add_one`: summing over pairs `(c, p - c)` with `c ≤ p ≤ 2 K`
  equals the square `range K × range K` when the family vanishes off that square.
* `sum_range_pow_mul_mul_sum_range_pow_mul_of_pow_eq_zero`: the product of two sums truncated
  at a vanishing power `eᵏ = 0` is the truncation of their Cauchy product.
* `sum_sum_range_eq_of_eq_zero_right`: enlarging both ranges of a double sum that vanishes outside
  a rectangle.
* `sum_range_ite_pair_of_eq_add_one`, `sum_range_ite_pair_of_eq`,
  `sum_range_ite_pair_of_lt`: evaluate an alternating-pair sum at either partner or below all pairs.
* `sum_range_eq_of_eq_zero_off_pair` and `sum_range_eq_of_eq_zero_off_triple`: convenient
  specializations to supports of size two and three.
* `sum_range_add_add`: splitting a `range n` sum into a prefix, a block, and a suffix.
* `sum_sum_range_split_blocks`: splitting a double sum over the blocks of a word at one position
  into the blocks containing it, those before it, and those after it.
* `Finset.prod_range_prod_range_add`, `Finset.prod_range_prod_range_self_add`: a product of
  `f (p + q)` over a rectangle, or over the pairs `p < q` in a range, as a product over strings of
  consecutive values, as in the Clebsch–Gordan rule.
* `sum_range_min_add_two`: the two-step recurrence satisfied by the sums
  `∑_{i ≤ min j r} c^i a (j + r − 2i)`.
* `sum_range_min_zero`: the base case `j = 0` of that recurrence, which its `j + 1` cannot state.
* `two_mul_sum_range_pair`: twice the sum of the products over the pairs `i < j < k` is the
  square of the sum minus the sum of the squares.
* `sum_range_succ_smul_pow_sub`, `sum_range_succ_smul_pow_sub'`: the Horner recursion
  `V (m + 1) = c (m + 1) • 1 + a * V m = c (m + 1) • 1 + V m * a` for the convolutions
  `V m = ∑ k ∈ range (m + 1), c k • a ^ (m - k)` of scalars with the powers of `a`.
* `Finset.sum_range_succ_eq_sum_range_add`: regroup a sum whose successive terms split into
  adjacent contributions, retaining the final boundary term.
* `Finset.prod_range_two_mul`, `Finset.sum_range_two_mul`: split a product or sum over
  `range (2 * k)` into its even and odd indices.
* `Finset.prod_range_two_mul_add_one`, `Finset.sum_range_two_mul_add_one`: split a product or sum
  over `range (2 * k + 1)` into its even and odd indices.
* `Finset.sum_range_pow_mul_of_sq_eq_neg_one`: for `u² = -1`, split a sum `∑_{k < N} uᵏ aₖ`
  into its even and odd terms.
* `Finset.prod_range_add_sub_eq`, `Finset.sum_range_add_sub_eq`: reverse the order of `k`
  consecutive factors or terms, `∏_{i<k} f(a+k-i) = ∏_{i<k} f(a+i+1)`.
* `Finset.prod_range_add_steps_eq`, `Finset.sum_range_add_steps_eq`: the product or sum of
  `f (e k) (e (k + 1))` along a sequence `e` that follows `c` up to time `m` and then `d` splits
  into the products or sums along the steps of `c` and of `d`.
* `Finset.prod_range_reflect_steps`, `Finset.sum_range_reflect_steps`: the product or sum of `f`
  along the steps of the reversed walk `k ↦ d (l - k)` is the product or sum of `f` with swapped
  arguments along the steps of `d`.
* `Finset.prod_range_two_mul_add_one_eq_prod_mul_mul`,
  `Finset.sum_range_two_mul_add_one_eq_sum_add_add`: split a product or sum over `range (2 * k + 1)`
  into the pairs of indices `i` and `2 * k - i` with `i < k`, and the middle index `k`.
* `Finset.prod_range_succ_eq_prod_mul_mul_ite`, `Finset.sum_range_succ_eq_sum_add_add_ite`: split a
  product or sum over `range (k + 1)` into the pairs of indices `i` and `k - i` with `2 * i < k`
  and, for even `k`, the middle index `k / 2`.
* `Finset.prod_range_ite_lt`, `Finset.sum_range_ite_lt`: a product or sum over `range n` whose
  factors past `x ≤ n` are replaced by `1` or `0` is the product or sum over `range x`.
* `Finset.prod_range_ite_add_eq`, `Finset.sum_range_ite_add_eq`: a product or sum over `r ≤ n`
  supported on `r + d = k` is the factor or term at `r = k - d`, if those beyond `n` are trivial.
* `Finset.prod_range_eq_mul_prod_range_succ`, `Finset.sum_range_eq_add_sum_range_succ`: shift
  the index of a product or sum over `range n` whose factor or term at the top index `n` is
  trivial.
* `Finset.prod_range_eq_prod_mul_prod_sub`, `Finset.sum_range_eq_sum_add_sum_sub`: split a
  product or sum over `range n` at `k ≤ n` into a prefix over `range k` and a shifted tail over
  `range (n - k)`.
* `Finset.prod_range_add_div_ite_eq`, `Finset.sum_range_add_sub_ite_eq`: telescoping with step
  `d`, `∑_{i < m + d} (y_i - y_{i - d}) = ∑_{m ≤ i < m + d} y_i` with `y_{i - d} = 0` for `i < d`.
* `Finset.four_dvd_sum_range_two_mul_add_one`: a sum over `range (2 * k + 1)` of even terms,
  symmetric under `i ↦ 2 * k - i` and vanishing at the middle index `k`, is divisible by `4`.
* `Finset.prod_card_filter_lt_card_filter_gt`, `Finset.sum_card_filter_lt_card_filter_gt`: reindex
  a product or sum over a finite subset `s` of a linear order by the number of elements of `s`
  before each element.
* `Finset.prod_range_mul_eq_prod_prod`, `Finset.sum_range_mul_eq_sum_sum`: split a product or
  sum over `range (n * q)` into `q` consecutive blocks of `n` terms.
* `Finset.sum_range_two_mul_succ`: the sum `∑_{i=1}^{m} 2i` of the first `m` positive even
  numbers is `m (m + 1)`.
* `Finset.sum_range_add_two_mul`: the sum `∑_{j<J} (D + 2j + 1)` of an arithmetic progression
  with common difference `2` is `J (D + J)`.
* `Finset.sum_range_min_add_one_sub_two_mul`: the Clebsch–Gordan dimension count
  `∑_{k ≤ min m n} (m + n - 2k + 1) = (m + 1)(n + 1)`.
* `TauCeti.prod_range_mul_eq_prod_range_mul`: iterating a first-order recurrence
  `aₖ t(k + 1) = bₖ t(k)` from `n` to `n + m`.
* `Finset.sum_range_sum_range_sub_eq_sum_range_mul`: `∑_{j < i < n} (aᵢ - aⱼ)` is
  `∑_{i < n} (2 i + 1 - n) aᵢ`.
* `Finset.sum_range_succ_sum_range_add_one_add_one_add_sum_range`: shifting both indices of a
  triangular double sum over `j < i ≤ n` changes it only by terms with `j = 0` or `i = n + 1`.
* `Finset.sum_range_succ_sum_range`: split a double sum over `i ≤ p` and `k < p` by the position
  of `k` relative to `i`, collecting the terms with `k < i` at `i - 1` and the others at `i`.
* `Finset.sum_range_sum_range_split_gap`: split a double sum over `range n × range n` by the gap
  `N` between the indices into the pairs with `k < l - N`, those with `l < k - N` and those with
  `|k - l| ≤ N`, as in Bony's decomposition of a product of two Littlewood–Paley partial sums.
-/

public section

namespace Finset

/-- The sum of squared successive differences is the difference of the endpoint squares
minus twice the left-endpoint weighted sum of differences. -/
theorem sum_range_sq_sub_eq {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range n, (f (i + 1) - f i) ^ 2 =
      f n ^ 2 - f 0 ^ 2 - 2 * ∑ i ∈ range n, f i * (f (i + 1) - f i) := by
  rw [← sum_range_sub (fun i ↦ f i ^ 2) n, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- **Telescoping over a rectangle.** The double sum of the mixed second differences of `φ` over
`range k × range l` is the alternating sum of the values of `φ` at the four corners. -/
theorem sum_range_sum_range_sub {M : Type*} [AddCommGroup M] (φ : ℕ → ℕ → M) (k l : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range l, (φ i j - φ (i + 1) j - φ i (j + 1) + φ (i + 1) (j + 1)) =
      φ 0 0 - φ k 0 - φ 0 l + φ k l := by
  have h (i : ℕ) : ∑ j ∈ range l, (φ i j - φ (i + 1) j - φ i (j + 1) + φ (i + 1) (j + 1)) =
      (φ i 0 - φ i l) - (φ (i + 1) 0 - φ (i + 1) l) := by
    rw [← sum_range_sub', ← sum_range_sub', ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by abel
  simp_rw [h]
  rw [sum_range_sub' fun i => φ i 0 - φ i l]
  abel

/-- Regroup a sum whose initial term is `g 0` and whose successive terms are
`g (k + 1) + h k`, retaining the final contribution `g n`. -/
theorem sum_range_succ_eq_sum_range_add {M : Type*} [AddCommMonoid M]
    {f g h : ℕ → M} {n : ℕ} (hzero : f 0 = g 0)
    (hsucc : ∀ k < n, f (k + 1) = g (k + 1) + h k) :
    ∑ k ∈ range (n + 1), f k = (∑ k ∈ range n, (g k + h k)) + g n := by
  rw [sum_range_succ', hzero,
    sum_congr rfl (fun k hk ↦ hsucc k (mem_range.mp hk)), sum_add_distrib, sum_add_distrib]
  have hshift := (sum_range_succ' g n).symm.trans (sum_range_succ g n)
  simpa only [add_assoc, add_left_comm, add_comm] using congrArg (· + ∑ k ∈ range n, h k) hshift

/-- A product over `range (2 * k)` splits into its factors at even and at odd indices. -/
@[to_additive sum_range_two_mul /-- A sum over `range (2 * k)` splits into its terms at even
and at odd indices. -/]
theorem prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ i ∈ range (2 * k), g i =
      (∏ j ∈ range k, g (2 * j)) * ∏ j ∈ range k, g (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, ih,
      prod_range_succ (fun j => g (2 * j)) k, prod_range_succ (fun j => g (2 * j + 1)) k]
    ac_rfl

/-- A product over `range (2 * k + 1)` splits into its factors at even and at odd indices. -/
@[to_additive sum_range_two_mul_add_one /-- A sum over `range (2 * k + 1)` splits into its terms at
even and at odd indices. -/]
theorem prod_range_two_mul_add_one {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ i ∈ range (2 * k + 1), g i =
      (∏ j ∈ range (k + 1), g (2 * j)) * ∏ j ∈ range k, g (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ (fun j => g (2 * j)) (k + 1), prod_range_succ (fun j => g (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ac_rfl

/-- For `u² = -1`, a sum `∑_{k < N} uᵏ aₖ` splits into its even and odd terms,
`∑_{k < (N+1)/2} (-1)ᵏ a_{2k} + u ∑_{k < N/2} (-1)ᵏ a_{2k+1}`. -/
theorem sum_range_pow_mul_of_sq_eq_neg_one {R : Type*} [CommRing R] {u : R} (hu : u ^ 2 = -1)
    (a : ℕ → R) (N : ℕ) :
    ∑ k ∈ range N, u ^ k * a k =
      ∑ k ∈ range ((N + 1) / 2), (-1) ^ k * a (2 * k) +
        u * ∑ k ∈ range (N / 2), (-1) ^ k * a (2 * k + 1) := by
  have hpow (k : ℕ) : u ^ (2 * k) = (-1) ^ k := by rw [pow_mul, hu]
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [sum_range_two_mul, show (2 * M + 1) / 2 = M by omega, show 2 * M / 2 = M by omega,
      mul_sum]
    simp only [hpow, pow_succ]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  · rw [sum_range_two_mul_add_one, show (2 * M + 1 + 1) / 2 = M + 1 by omega,
      show (2 * M + 1) / 2 = M by omega, mul_sum]
    simp only [hpow, pow_succ]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring

/-- Reversing the order of `k` consecutive factors: `∏_{i<k} f(a+k-i) = ∏_{i<k} f(a+i+1)`. -/
@[to_additive /-- Reversing the order of `k` consecutive terms:
`∑_{i<k} f(a+k-i) = ∑_{i<k} f(a+i+1)`. -/]
theorem prod_range_add_sub_eq {M : Type*} [CommMonoid M] (f : ℕ → M) (a k : ℕ) :
    ∏ i ∈ range k, f (a + k - i) = ∏ i ∈ range k, f (a + i + 1) := by
  rw [← prod_range_reflect (fun i ↦ f (a + i + 1))]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  congr 1
  omega

/-- The product of `f` along the first `m + l` steps of a sequence `e` that agrees with `c` up to
time `m` and then follows `d`, `e (m + k) = d k`, splits into the products of `f` along the steps
of `c` and of `d`. -/
@[to_additive /-- The sum of `f` along the first `m + l` steps of a sequence `e` that agrees with
`c` up to time `m` and then follows `d`, `e (m + k) = d k`, splits into the sums of `f` along the
steps of `c` and of `d`. -/]
theorem prod_range_add_steps_eq {α M : Type*} [CommMonoid M] (f : α → α → M) {c d e : ℕ → α}
    {m l : ℕ} (hc : ∀ k ≤ m, e k = c k) (hd : ∀ k ≤ l, e (m + k) = d k) :
    ∏ k ∈ range (m + l), f (e k) (e (k + 1)) =
      (∏ k ∈ range m, f (c k) (c (k + 1))) * ∏ k ∈ range l, f (d k) (d (k + 1)) := by
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [hc k hk.le, hc (k + 1) hk]
  · refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [hd k hk.le, add_assoc, hd (k + 1) hk]

/-- The product of `f` along the steps of the reversed walk `k ↦ d (l - k)` is the product of `f`
with swapped arguments along the steps of `d`. -/
@[to_additive /-- The sum of `f` along the steps of the reversed walk `k ↦ d (l - k)` is the sum
of `f` with swapped arguments along the steps of `d`. -/]
theorem prod_range_reflect_steps {α M : Type*} [CommMonoid M] (f : α → α → M) (d : ℕ → α)
    (l : ℕ) :
    ∏ k ∈ range l, f (d (l - k)) (d (l - (k + 1))) = ∏ k ∈ range l, f (d (k + 1)) (d k) := by
  simpa only [zero_add, Nat.sub_sub, Nat.add_sub_cancel] using
    prod_range_add_sub_eq (fun i ↦ f (d i) (d (i - 1))) 0 l

/-- A product over `i ≤ k` splits into the products over the pairs of indices `i` and `k - i` with
`2 * i < k` and, if `k` is even, the factor at the middle index `k / 2`. -/
@[to_additive /-- A sum over `i ≤ k` splits into the sums over the
pairs of indices `i` and `k - i` with `2 * i < k` and, if `k` is even, the term at the middle index
`k / 2`. -/]
theorem prod_range_succ_eq_prod_mul_mul_ite {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ i ∈ range (k + 1), f i =
      (∏ i ∈ range ((k + 1) / 2), (f i * f (k - i))) * if Even k then f (k / 2) else 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← hm]
  -- The indices from `m` on are the middle one, if `k` is even, and `k - i` for `i < m`.
  have hmid : ∏ i ∈ range (k + 1 - 2 * m), f (m + i) = if Even k then f (k / 2) else 1 := by
    split_ifs with hk <;> rw [Nat.even_iff] at hk
    · rw [show k + 1 - 2 * m = 1 by omega, prod_range_one, show m + 0 = k / 2 by omega]
    · rw [show k + 1 - 2 * m = 0 by omega, prod_range_zero]
  have htop : ∏ i ∈ range m, f (m + (k + 1 - 2 * m) + i) = ∏ i ∈ range m, f (k - i) := by
    rw [← prod_range_reflect]
    exact prod_congr rfl fun i hi ↦ congrArg f (by have := mem_range.1 hi; omega)
  rw [show k + 1 = m + (k + 1 - 2 * m) + m by omega, prod_range_add, prod_range_add, hmid, htop,
    prod_mul_distrib, mul_right_comm]

/-- A product over `range (2 * k + 1)` splits into the products over the pairs of indices `i` and
`2 * k - i` with `i < k`, and the factor at the middle index `k`. -/
@[to_additive sum_range_two_mul_add_one_eq_sum_add_add /-- A sum over `range (2 * k + 1)` splits
into the sums over the pairs of indices `i` and `2 * k - i` with `i < k`, and the term at the middle
index `k`. -/]
theorem prod_range_two_mul_add_one_eq_prod_mul_mul {M : Type*} [CommMonoid M] (f : ℕ → M)
    (k : ℕ) : ∏ i ∈ range (2 * k + 1), f i = (∏ i ∈ range k, (f i * f (2 * k - i))) * f k := by
  rw [prod_range_succ_eq_prod_mul_mul_ite, ite_eq_left (even_two_mul k),
    show (2 * k + 1) / 2 = k by omega, Nat.mul_div_cancel_left _ two_pos]

/-- The product of the factors of even index `2k`, `k < (N + 1) / 2`, among the first `N`. -/
@[to_additive /-- The sum of the terms of even index `2k`, `k < (N + 1) / 2`, among the first
`N`. -/]
theorem prod_range_ite_even {M : Type*} [CommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∏ j ∈ range N, (if Even j then g (j / 2) else 1) = ∏ k ∈ range ((N + 1) / 2), g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ⟨k, rfl⟩, show (k + k + 1 + 1) / 2 = (k + k + 1) / 2 + 1 by omega,
        prod_range_succ, show (k + k) / 2 = (k + k + 1) / 2 by omega]
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), mul_one,
        show (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 by omega]

/-- A product over `j ≤ n` whose odd-index factors are `1` is the product of its even-index
factors, `∏_{k ≤ n/2} f (2k)`. -/
@[to_additive sum_range_succ_eq_sum_two_mul /-- A sum over `j ≤ n` whose odd-index terms vanish
is the sum of its even-index terms, `∑_{k ≤ n/2} f (2k)`. -/]
theorem prod_range_succ_eq_prod_two_mul {M : Type*} [CommMonoid M] {n : ℕ} {f : ℕ → M}
    (hf : ∀ k, 2 * k + 1 ≤ n → f (2 * k + 1) = 1) :
    ∏ j ∈ range (n + 1), f j = ∏ k ∈ range (n / 2 + 1), f (2 * k) := by
  rw [show n / 2 + 1 = (n + 1 + 1) / 2 by omega, ← prod_range_ite_even]
  refine prod_congr rfl fun j hj ↦ ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · simp
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), hf k (by simpa [Nat.lt_succ_iff] using hj)]

/-- Restricting a product over `range n` to the indices below `x ≤ n`, by replacing the other
factors with `1`, gives the product over `range x`. -/
@[to_additive /-- Restricting a sum over `range n` to the indices below `x ≤ n`, by replacing the
other terms with `0`, gives the sum over `range x`. -/]
theorem prod_range_ite_lt {M : Type*} [CommMonoid M] (f : ℕ → M) {x n : ℕ} (h : x ≤ n) :
    ∏ r ∈ range n, (if r < x then f r else 1) = ∏ r ∈ range x, f r := by
  rw [← prod_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  omega

/-- A product over `r ≤ n` of factors supported on `r + d = k` picks out the factor at `r = k - d`,
provided the factors are `1` beyond `n`. -/
@[to_additive /-- A sum over `r ≤ n` of terms supported on `r + d = k` picks out the term at
`r = k - d`, provided the terms vanish beyond `n`. -/]
theorem prod_range_ite_add_eq {M : Type*} [CommMonoid M] (n d k : ℕ) (f : ℕ → M)
    (hf : ∀ t, n < t → f t = 1) :
    ∏ r ∈ range (n + 1), (if k = r + d then f r else 1) = if d ≤ k then f (k - d) else 1 := by
  split_ifs with hdk
  · simp_rw [show ∀ r, (k = r + d) ↔ (k - d = r) by omega, prod_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · exact (hf _ (by omega)).symm
  · exact prod_eq_one fun r _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)

/-- Shifting the index of a product over `range n` whose factor at the top index `n` is `1`. -/
@[to_additive /-- Shifting the index of a sum over `range n` whose term at the top index `n`
vanishes. -/]
theorem prod_range_eq_mul_prod_range_succ {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ}
    (hf : f n = 1) :
    ∏ l ∈ range n, f l = f 0 * ∏ l ∈ range n, f (l + 1) := by
  have h := prod_range_succ f n
  rw [prod_range_succ', hf, mul_one] at h
  rw [← h, mul_comm]

/-- Splitting a product over `range n` at `k ≤ n` into the prefix over `range k` and the shifted
tail over `range (n - k)`. -/
@[to_additive
  /-- Splitting a sum over `range n` at `k ≤ n` into the prefix over `range k` and the shifted
  tail over `range (n - k)`. -/]
theorem prod_range_eq_prod_mul_prod_sub {M : Type*} [CommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hk : k ≤ n) :
    ∏ p ∈ range n, f p = (∏ p ∈ range k, f p) * ∏ t ∈ range (n - k), f (k + t) := by
  have h := prod_range_add f k (n - k)
  rwa [Nat.add_sub_of_le hk] at h

/-- **Telescoping with step `d`.** `∏_{i < m + d} y_i / y_{i - d} = ∏_{m ≤ i < m + d} y_i`, with
`y_{i - d}` read as `1` for `i < d`. -/
@[to_additive /-- **Telescoping with step `d`.**
`∑_{i < m + d} (y_i - y_{i - d}) = ∑_{m ≤ i < m + d} y_i`, with `y_{i - d}` read as `0` for
`i < d`. -/]
theorem prod_range_add_div_ite_eq {G : Type*} [CommGroup G] (y : ℕ → G) (m d : ℕ) :
    ∏ i ∈ range (m + d), (y i / if d ≤ i then y (i - d) else 1) =
      ∏ i ∈ range d, y (m + i) := by
  have hshift : ∏ i ∈ range (m + d), (if d ≤ i then y (i - d) else 1) = ∏ i ∈ range m, y i := by
    rw [add_comm m d, prod_range_add,
      prod_eq_one fun i hi ↦ ite_eq_right (by simpa using hi), one_mul]
    exact prod_congr rfl fun i _ ↦ by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [prod_div_distrib, hshift, prod_range_add, mul_div_cancel_left]

/-- A sum over `range (2 * k + 1)` of a family that is symmetric under `i ↦ 2 * k - i`, vanishes
at the middle index `k` and takes even values on `0, …, 2 * k`, is divisible by `4`: it is twice
the sum over `i < k`. -/
theorem four_dvd_sum_range_two_mul_add_one {R : Type*} [Semiring R] (k : ℕ) (h : ℕ → R)
    (hsym : ∀ i ≤ 2 * k, h (2 * k - i) = h i) (hk : h k = 0) (h2 : ∀ i ≤ 2 * k, 2 ∣ h i) :
    4 ∣ ∑ i ∈ range (2 * k + 1), h i := by
  rw [sum_range_two_mul_add_one_eq_sum_add_add, hk, add_zero]
  refine dvd_sum fun i hi ↦ ?_
  have hi : i ≤ 2 * k := by rw [mem_range] at hi; omega
  rw [hsym i hi, ← two_mul, ← two_add_two_eq_four, ← two_mul]
  exact mul_dvd_mul_left 2 (h2 i hi)

/-- Reindexing a product over a finite subset `s` of a linear order by the number `i` of elements
of `s` before each element; there are then `#s - 1 - i` elements of `s` after it. -/
@[to_additive /-- Reindexing a sum over a finite subset `s` of a linear order by the number `i` of
elements of `s` before each element; there are then `#s - 1 - i` elements of `s` after it. -/]
theorem prod_card_filter_lt_card_filter_gt {α M : Type*} [LinearOrder α] [CommMonoid M]
    (s : Finset α) (f : ℕ → ℕ → M) :
    ∏ x ∈ s, f #{y ∈ s | y < x} #{y ∈ s | x < y} = ∏ i ∈ range #s, f i (#s - 1 - i) := by
  -- The elements of `s` other than `x` are those before `x` and those after `x`.
  have hcard {x : α} (hx : x ∈ s) : #{y ∈ s | x < y} = #s - 1 - #{y ∈ s | y < x} := by
    have h1 : {y ∈ s | ¬y < x}.erase x = {y ∈ s | x < y} := by
      ext y
      simp only [mem_erase, mem_filter, not_lt]
      grind
    have h2 := card_erase_add_one (s := {y ∈ s | ¬y < x}) (mem_filter.2 ⟨hx, lt_irrefl x⟩)
    have h3 := card_filter_add_card_filter_not (s := s) (· < x)
    rw [h1] at h2
    omega
  -- The number of elements before `x` is strictly increasing in `x`, with values below `#s`.
  have hinj : Set.InjOn (fun x => #{y ∈ s | y < x}) s :=
    StrictMonoOn.injOn fun x hx x' _ hxx' => card_lt_card <|
      (ssubset_iff_of_subset fun y hy =>
        mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.trans hxx'⟩).2
        ⟨x, mem_filter.2 ⟨hx, hxx'⟩, fun h => lt_irrefl x (mem_filter.1 h).2⟩
  have himage : s.image (fun x => #{y ∈ s | y < x}) = range #s :=
    eq_of_subset_of_card_le (fun i hi => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        exact mem_range.2 (card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩)))
      (by rw [card_range, card_image_of_injOn hinj])
  rw [← himage, prod_image hinj]
  exact prod_congr rfl fun x hx => by rw [hcard hx]

/-- A product over `range (n * q)` is the product of `q` consecutive blocks of `n` factors. -/
@[to_additive sum_range_mul_eq_sum_sum
  /-- A sum over `range (n * q)` is the sum of `q` consecutive blocks of `n` terms. -/]
theorem prod_range_mul_eq_prod_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (n q : ℕ) :
    ∏ l ∈ range (n * q), f l = ∏ j ∈ range q, ∏ l ∈ range n, f (n * j + l) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]

/-- A product over `range (n * q)` whose factors are trivial off the multiples of `n` is the product
of the factors at `n * j` for `j < q`. -/
@[to_additive sum_range_mul_ite_dvd
  /-- A sum over `range (n * q)` whose terms vanish off the multiples of `n` is the sum of the terms
  at `n * j` for `j < q`. -/]
theorem prod_range_mul_ite_dvd {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (hn : 0 < n)
    (q : ℕ) : ∏ l ∈ range (n * q), (if n ∣ l then f l else 1) = ∏ j ∈ range q, f (n * j) := by
  rw [prod_range_mul_eq_prod_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_eq_single_of_mem 0 (mem_range.mpr hn) fun l hl hl₀ ↦ ?_]
  · simp
  · rw [ite_eq_right]
    rw [Nat.dvd_add_right (dvd_mul_right n j)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hl₀) (mem_range.mp hl)

/-- The sum `∑_{i=1}^{m} 2i` of the first `m` positive even numbers is `m (m + 1)`. It is, for
instance, the exponent of the leading power of `q` in `∏_{i=1}^{m} (q^{2i} - 1)`. -/
theorem sum_range_two_mul_succ (m : ℕ) : ∑ i ∈ range m, 2 * (i + 1) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ih]; ring

/-- The sum of the arithmetic progression `D + 1, D + 3, …, D + 2J - 1` of `J` terms with
common difference `2` is `J (D + J)`. -/
theorem sum_range_add_two_mul (D J : ℕ) :
    ∑ j ∈ range J, (D + 2 * j + 1) = J * (D + J) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

/-- The Clebsch–Gordan dimension count: the numbers `m + n - 2k + 1` for `k ≤ min m n` add up to
`(m + 1)(n + 1)`. Reflecting the sum turns the descending terms into the ascending arithmetic
progression starting at `|m - n| + 1`. -/
theorem sum_range_min_add_one_sub_two_mul (m n : ℕ) :
    ∑ k ∈ range (min m n + 1), (m + n - 2 * k + 1) = (m + 1) * (n + 1) := by
  rw [← sum_range_reflect]
  have hrw : ∀ j ∈ range (min m n + 1),
      m + n - 2 * (min m n + 1 - 1 - j) + 1 = (m + n - 2 * min m n) + 2 * j + 1 := by
    intro j hj
    have hj' : j ≤ min m n := by simpa [Nat.lt_succ_iff] using hj
    omega
  rw [sum_congr rfl hrw, sum_range_add_two_mul]
  rcases Nat.le_total m n with h | h
  · rw [Nat.min_eq_left h, show m + n - 2 * m + (m + 1) = n + 1 by omega]
  · rw [Nat.min_eq_right h, show m + n - 2 * n + (n + 1) = m + 1 by omega, mul_comm]

/-- Reindex a finite sum by subtracting the two weights of its inner index. For each pair of
exponents `m < M`, `n < N`, the admissible indices are those `i ∈ s` with `x i ≤ m` and `y i ≤ n`.
The inverse map adds the weights back, sending `(a, i, q)` to `(q + x i, a + y i, i)`. -/
theorem sum_range_weighted_diag_flip {ι B : Type*} [AddCommMonoid B]
    (s : Finset ι) (x y : ι → ℕ) {M N : ℕ} {I : ℕ → ℕ → Finset ι}
    (hI : ∀ m < M, ∀ n < N, ∀ i, i ∈ I m n ↔ i ∈ s ∧ x i ≤ m ∧ y i ≤ n)
    (F : ℕ → ℕ → ι → B) :
    ∑ w ∈ (range M ×ˢ range N).sigma (fun mn => I mn.1 mn.2), F w.1.1 w.1.2 w.2 =
      ∑ w ∈ range N ×ˢ s ×ˢ range M with w.1 + y w.2.1 < N ∧ w.2.2 + x w.2.1 < M,
        F (w.2.2 + x w.2.1) (w.1 + y w.2.1) w.2.1 := by
  symm
  refine sum_nbij' (fun w => ⟨(w.2.2 + x w.2.1, w.1 + y w.2.1), w.2.1⟩)
    (fun w => (w.1.2 - y w.2, w.2, w.1.1 - x w.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, i, q⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    obtain ⟨⟨_, hi, _⟩, ha, hq⟩ := h
    simp [hI _ hq _ ha, hi, ha, hq]
  · rintro ⟨⟨m, n⟩, i⟩ h
    simp only [mem_sigma, mem_product, mem_range] at h
    obtain ⟨⟨hm, hn⟩, hi⟩ := h
    obtain ⟨hi, hx, hy⟩ := (hI m hm n hn i).mp hi
    simp [hi, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, hm, hn,
      lt_of_le_of_lt (Nat.sub_le n (y i)) hn, lt_of_le_of_lt (Nat.sub_le m (x i)) hm]
  · rintro ⟨a, i, q⟩ _
    simp
  · rintro ⟨⟨m, n⟩, i⟩ h
    simp only [mem_sigma, mem_product, mem_range] at h
    obtain ⟨⟨hm, hn⟩, hi⟩ := h
    obtain ⟨_, hx, hy⟩ := (hI m hm n hn i).mp hi
    simp only [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]

/-- Nested-sum form of `sum_range_weighted_diag_flip`. When shifted terms outside the
original rectangle vanish, the new sum runs over the full product `range N ×ˢ s ×ˢ range M`.
The middle index runs over the arbitrary finite set `s`. -/
theorem sum_range_weighted_diag_flip_of_eq_zero {ι B : Type*} [AddCommMonoid B]
    (s : Finset ι) (x y : ι → ℕ) {M N : ℕ} {I : ℕ → ℕ → Finset ι}
    (hI : ∀ m < M, ∀ n < N, ∀ i, i ∈ I m n ↔ i ∈ s ∧ x i ≤ m ∧ y i ≤ n)
    (F : ℕ → ℕ → ι → B)
    (hzero : ∀ a < N, ∀ i ∈ s, ∀ q < M, N ≤ a + y i ∨ M ≤ q + x i →
      F (q + x i) (a + y i) i = 0) :
    ∑ m ∈ range M, ∑ n ∈ range N, ∑ i ∈ I m n, F m n i =
      ∑ a ∈ range N, ∑ i ∈ s, ∑ q ∈ range M, F (q + x i) (a + y i) i := by
  have h := sum_range_weighted_diag_flip s x y hI F
  rw [sum_sigma, sum_product, sum_filter_of_ne] at h
  · simpa only [sum_product] using h
  · rintro ⟨a, i, q⟩ hmem hne
    simp only [mem_product, mem_range] at hmem
    obtain ⟨ha, hi, hq⟩ := hmem
    exact not_or.mp (mt (hzero a ha i hi q hq) hne) |>.imp Nat.lt_of_not_ge Nat.lt_of_not_ge

/-- A coefficient-one normal-ordering identity for three sequences gives a factorization of their
finite generating sums, provided the reordered terms vanish when `N ≤ p + k` or `N ≤ q + k`.
The inner index `k` contributes one power of each parameter per step, giving the factor
`(t * u) ^ k`. The scalar parameters only need a commutative monoid. The products of coefficients
are left-associated, so their multiplication can be nonassociative. -/
theorem sum_smul_mul_sum_smul_of_mul_eq_sum {R : Type*} [CommMonoid R]
    {B : Type*} [NonUnitalNonAssocSemiring B] [DistribSMul R B] [IsScalarTower R R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (Dx Dy Dz : ℕ → B) (N : ℕ)
    (hno : ∀ m n, Dx m * Dy n =
      ∑ k ∈ range (min m n + 1), Dy (n - k) * Dz k * Dx (m - k))
    (hzero : ∀ p k q : ℕ, N ≤ p + k ∨ N ≤ q + k → Dy p * Dz k * Dx q = 0)
    (t u : R) :
    (∑ m ∈ range N, t ^ m • Dx m) * (∑ n ∈ range N, u ^ n • Dy n) =
      (∑ p ∈ range N, u ^ p • Dy p) * (∑ k ∈ range N, (t * u) ^ k • Dz k) *
        (∑ q ∈ range N, t ^ q • Dx q) := by
  rw [sum_mul_sum]
  simp only [smul_mul_smul_comm, hno, smul_sum]
  rw [sum_range_weighted_diag_flip_of_eq_zero (range N) id id
    (I := fun m n => range (min m n + 1))]
  · conv_rhs => simp only [sum_mul_sum, ← sum_product']
    simp only [sum_product, smul_mul_smul_comm, id_eq, Nat.add_sub_cancel, mul_pow, pow_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · intro m hm n _ k
    simp only [mem_range, Nat.lt_succ_iff, le_min_iff, id_eq]
    omega
  · intro p _ k _ q _ h
    simp only [id_eq, Nat.add_sub_cancel, hzero p k q h, smul_zero]

end Finset

namespace TauCeti

open Finset

/-- The quotient of the image of the product of the first `n` iterates by that product
is the quotient of the last iterate by the initial value. -/
@[to_additive /-- Applying an additive endomorphism to the sum of the first `n` iterates
and subtracting that sum gives the last iterate minus the initial value. -/]
theorem map_prod_iterate_div {F M : Type*} [CommGroup M] [FunLike F M M] [MonoidHomClass F M M]
    (f : F) (n : ℕ) (x : M) :
    f (∏ i ∈ Finset.range n, f^[i] x) / ∏ i ∈ Finset.range n, f^[i] x = f^[n] x / x := by
  simp only [map_prod, ← Finset.prod_div_distrib, ← Function.iterate_succ_apply']
  exact Finset.prod_range_div (fun i ↦ f^[i] x) n

/-- If `f^[n] x = x` for a monoid endomorphism `f` of a commutative group, then the product of
`f^[i] (x / f x)` over `i ∈ range n` telescopes to `1`. -/
@[to_additive /-- If `f^[n] x = x` for an additive monoid endomorphism `f` of an additive
commutative group, then the sum of `f^[i] (x - f x)` over `i ∈ range n` telescopes to `0`. -/]
theorem prod_range_iterate_div_eq_one_of_iterate_eq {F M : Type*} [CommGroup M]
    [FunLike F M M] [MonoidHomClass F M M] (f : F) {n : ℕ} {x : M} (hx : f^[n] x = x) :
    ∏ i ∈ Finset.range n, f^[i] (x / f x) = 1 := by
  simp only [iterate_map_div, ← Function.iterate_succ_apply, Finset.prod_range_div',
    Function.iterate_zero_apply, hx, div_self']

/-- Replacing a summation over `Finset.Ioo 0 n` by one over `Finset.range n`, provided the
summand at `0` vanishes. -/
theorem sum_Ioo_eq_sum_range {N : Type*} [AddCommMonoid N] (n : ℕ) (g : ℕ → N)
    (hg : g 0 = 0) : ∑ c ∈ Ioo 0 n, g c = ∑ c ∈ range n, g c := by
  refine sum_subset (fun c hc ↦ ?_) fun c hc hc' ↦ ?_
  · simp only [mem_Ioo, mem_range] at hc ⊢
    omega
  · simp only [mem_range] at hc
    have hc0 : c = 0 := by
      by_contra hne
      exact hc' (mem_Ioo.2 ⟨by omega, hc⟩)
    rw [hc0, hg]

/-- Summing a two-variable family over the pairs `(c, p - c)` with `c ≤ p < K` is the same as
summing it over the square `range K × range K`, when the family vanishes off the triangle. -/
theorem sum_range_triangle {N : Type*} [AddCommMonoid N] (K : ℕ) (g : ℕ → ℕ → N)
    (hg : ∀ c q : ℕ, K ≤ c + q → g c q = 0) :
    ∑ p ∈ range K, ∑ c ∈ range (p + 1), g c (p - c) =
      ∑ c ∈ range K, ∑ q ∈ range K, g c q := by
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun c hc ↦ ?_
  simp only [mem_range] at hc
  exact sum_subset (range_subset_range.mpr (Nat.sub_le K c)) fun q _ hq ↦ by
    simp only [mem_range, not_lt] at hq
    exact hg c q (by omega)

/-- A sum over all antidiagonals below `k + l` equals the sum over the rectangle
`range k × range l`, provided the summand vanishes whenever the first coordinate is at least
`k` or the second coordinate is at least `l`. -/
theorem sum_range_add_antidiagonal_of_support
    {N : Type*} [AddCommMonoid N] (k l : ℕ) (f : ℕ × ℕ → N)
    (hf : ∀ i j, k ≤ i ∨ l ≤ j → f (i, j) = 0) :
    ∑ n ∈ range (k + l), ∑ ij ∈ antidiagonal n, f ij =
      ∑ i ∈ range k, ∑ j ∈ range l, f (i, j) := by
  simp_rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_triangle (k + l) (fun c q ↦ f (c, q)) fun c q h ↦ hf c q (by omega)]
  rw [← sum_subset (range_subset_range.2 (Nat.le_add_right k l)) fun i _ hi ↦
    sum_eq_zero fun j _ ↦ hf i j (.inl (by simpa using hi))]
  exact sum_congr rfl fun i _ ↦ (sum_subset (range_subset_range.2 (Nat.le_add_left l k))
    fun j _ hj ↦ hf i j (.inr (by simpa using hj))).symm

/-- Summing a two-variable family over the pairs `(c, p - c)` with `c ≤ p ≤ 2 K` is the same as
summing it over the square `range K × range K`, when the family vanishes as soon as one of its
arguments is at least `K`. -/
theorem sum_range_triangle_two_mul_add_one {N : Type*} [AddCommMonoid N] (K : ℕ)
    (g : ℕ → ℕ → N) (hg₁ : ∀ c q, K ≤ c → g c q = 0) (hg₂ : ∀ c q, K ≤ q → g c q = 0) :
    ∑ p ∈ range (2 * K + 1), ∑ c ∈ range (p + 1), g c (p - c) =
      ∑ c ∈ range K, ∑ q ∈ range K, g c q := by
  have hlast : ∑ c ∈ range (K + K + 1), g c (K + K - c) = 0 :=
    sum_eq_zero fun c _ => (le_or_gt K c).elim (hg₁ c _) fun _ => hg₂ c _ (by omega)
  rw [sum_range_succ, two_mul, hlast, add_zero, ← sum_range_add_antidiagonal_of_support K K
    (fun ij => g ij.1 ij.2) fun c q h => h.elim (hg₁ c q) (hg₂ c q)]
  simp_rw [Nat.sum_antidiagonal_eq_sum_range_succ g]

/-- Multiplying two sums `∑_{i < k} eⁱ uᵢ` and `∑_{j < k} eʲ vⱼ` truncated at a power `eᵏ = 0`
gives the truncation of their Cauchy product, since the terms of total degree at least `k`
vanish. -/
theorem sum_range_pow_mul_mul_sum_range_pow_mul_of_pow_eq_zero {R : Type*} [CommSemiring R]
    {e : R} {k : ℕ} (he : e ^ k = 0) (u v : ℕ → R) :
    (∑ i ∈ range k, e ^ i * u i) * ∑ j ∈ range k, e ^ j * v j =
      ∑ n ∈ range k, e ^ n * ∑ ij ∈ antidiagonal n, u ij.1 * v ij.2 := by
  classical
  let f : ℕ × ℕ → R := fun ij ↦
    if ij.1 < k ∧ ij.2 < k then e ^ (ij.1 + ij.2) * (u ij.1 * v ij.2) else 0
  have hsq : ∑ i ∈ range k, ∑ j ∈ range k, e ^ i * u i * (e ^ j * v j) =
      ∑ i ∈ range k, ∑ j ∈ range k, f (i, j) := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hi hj
    simp only [f, hi, hj, and_self, ↓reduceIte, pow_add]
    ring
  rw [sum_mul_sum, hsq, ← sum_range_add_antidiagonal_of_support k k f
    (fun i j h ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)), sum_range_add]
  have hhigh : ∑ n ∈ range k, ∑ ij ∈ antidiagonal (k + n), f ij = 0 := by
    refine sum_eq_zero fun n _ ↦ sum_eq_zero fun ij hij ↦ ?_
    have he' : e ^ (ij.1 + ij.2) = 0 := by
      rw [mem_antidiagonal.mp hij, pow_add, he, zero_mul]
    simp [f, he']
  rw [hhigh, add_zero]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_range] at hn
  rw [mem_antidiagonal] at hij
  have hk : ij.1 < k ∧ ij.2 < k := by omega
  simp only [f, hij, hk, and_self, ↓reduceIte]

/-- Enlarging both ranges of a double sum that vanishes for `b ≤ p` or `b < d`. -/
theorem sum_sum_range_eq_of_eq_zero_right {N : Type*} [AddCommMonoid N] {b K : ℕ} (hK : b ≤ K)
    (g : ℕ → ℕ → N) (hg : ∀ p d, b ≤ p ∨ b < d → g p d = 0) :
    ∑ p ∈ range b, ∑ d ∈ range (b + 1), g p d =
      ∑ p ∈ range K, ∑ d ∈ range (K + 1), g p d := by
  have inner : ∀ p : ℕ, ∑ d ∈ range (b + 1), g p d = ∑ d ∈ range (K + 1), g p d :=
    fun p ↦ sum_subset (range_subset_range.mpr (by omega)) fun d _ hd ↦ by
      simp only [mem_range, not_lt] at hd
      exact hg p d (Or.inr (by omega))
  have outer : ∑ p ∈ range b, ∑ d ∈ range (K + 1), g p d =
      ∑ p ∈ range K, ∑ d ∈ range (K + 1), g p d :=
    sum_subset (range_subset_range.mpr hK) fun p _ hp ↦ by
      simp only [mem_range, not_lt] at hp
      exact sum_eq_zero fun d _ ↦ hg p d (Or.inl hp)
  rw [← outer, ← sum_congr rfl fun p _ ↦ inner p]

/-- Shrinking a double range sum whose summands vanish outside the smaller square. -/
theorem sum_sum_range_eq_of_eq_zero {α : Type*} [AddCommMonoid α] {N M : ℕ}
    (hNM : N ≤ M) (f : ℕ → ℕ → α) (hf : ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0) :
    ∑ i ∈ range M, ∑ j ∈ range M, f i j = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  calc
    _ = ∑ i ∈ range M, ∑ j ∈ range (M + 1), f i j := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_range_succ, hf i M (Or.inr hNM), add_zero]
    _ = ∑ i ∈ range N, ∑ j ∈ range (N + 1), f i j :=
      (sum_sum_range_eq_of_eq_zero_right hNM f fun i j hij ↦
        hf i j (hij.imp_right Nat.le_of_lt)).symm
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_range_succ, hf i N (Or.inr le_rfl), add_zero]

/-- A sum of alternating pairs, evaluated at an index `j = 2a + s + 1` of the first kind: only the
`a`-th term contributes, and it equals `f (2a + s)`. -/
theorem sum_range_ite_pair_of_eq_add_one {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {s a m j : ℕ} (hj : j = 2 * a + s + 1) (ha : a < m) :
    ∑ b ∈ range m,
      ((if j = 2 * b + s + 1 then f (2 * b + s) else 0) -
        if j = 2 * b + s then f (2 * b + s + 1) else 0) =
      f (2 * a + s) := by
  subst hj
  rw [sum_eq_single a (fun b _ hb ↦ by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero])
    (fun h ↦ absurd (mem_range.2 ha) h), ite_eq_left rfl, ite_eq_right (by omega), sub_zero]

/-- A sum of alternating pairs, evaluated at an index `j = 2a + s` of the second kind: only the
`a`-th term contributes, and it equals `-f (2a + s + 1)`. -/
theorem sum_range_ite_pair_of_eq {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {s a m j : ℕ} (hj : j = 2 * a + s) (ha : a < m) :
    ∑ b ∈ range m,
      ((if j = 2 * b + s + 1 then f (2 * b + s) else 0) -
        if j = 2 * b + s then f (2 * b + s + 1) else 0) =
      -f (2 * a + s + 1) := by
  subst hj
  rw [sum_eq_single a (fun b _ hb ↦ by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero])
    (fun h ↦ absurd (mem_range.2 ha) h), ite_eq_left rfl, ite_eq_right (by omega), zero_sub]

/-- A sum of alternating pairs vanishes at an index `j < s`, below all the pairs. -/
theorem sum_range_ite_pair_of_lt {M : Type*} [AddCommGroup M] (f : ℕ → M) {s m j : ℕ}
    (hj : j < s) :
    ∑ b ∈ range m,
      ((if j = 2 * b + s + 1 then f (2 * b + s) else 0) -
        if j = 2 * b + s then f (2 * b + s + 1) else 0) = 0 :=
  sum_eq_zero fun b _ ↦ by rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- A sum over `Finset.range t` whose terms vanish outside two distinct positions is the sum of
the terms at those positions. -/
theorem sum_range_eq_of_eq_zero_off_pair {N : Type*} [AddCommMonoid N] {t : ℕ} {f : ℕ → N}
    {a b : ℕ} {v : N} (ha : a < t) (hb : b < t) (hab : a ≠ b)
    (hz : ∀ j < t, j ≠ a → j ≠ b → f j = 0) (hv : f a + f b = v) :
    ∑ j ∈ range t, f j = v :=
  (sum_eq_add_of_mem a b (mem_range.2 ha) (mem_range.2 hb) hab
    fun c hc h ↦ hz c (mem_range.1 hc) h.1 h.2).trans hv

/-- A sum over `Finset.range t` whose terms vanish outside three pairwise distinct positions is
the sum of the terms at those positions. -/
theorem sum_range_eq_of_eq_zero_off_triple {N : Type*} [AddCommMonoid N] {t : ℕ} {f : ℕ → N}
    {a b d : ℕ} {v : N} (ha : a < t) (hb : b < t) (hd : d < t) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (hz : ∀ j < t, j ≠ a → j ≠ b → j ≠ d → f j = 0)
    (hv : f a + f b + f d = v) : ∑ j ∈ range t, f j = v := by
  classical
  rw [← sum_subset (s₁ := ({a, b, d} : Finset ℕ)) (s₂ := range t)
    (fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa using by omega)
    (fun x hx hx' ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hx'
      exact hz x (mem_range.mp hx) hx'.1 hx'.2.1 hx'.2.2),
    sum_insert (by simp [hab, had]), sum_pair hbd, ← add_assoc, hv]

/-- Splitting a sum over `range n` into a prefix of length `p`, a block of length `d`, and the
remaining suffix. -/
theorem sum_range_add_add {N : Type*} [AddCommMonoid N] (g : ℕ → N) {p d n : ℕ}
    (h : p + d ≤ n) :
    ∑ j ∈ range n, g j =
      (∑ j ∈ range p, g j) + (∑ j ∈ range d, g (p + j)) +
        ∑ j ∈ range (n - p - d), g (p + d + j) := by
  have s1 : ∑ j ∈ range n, g j =
      (∑ j ∈ range p, g j) + ∑ j ∈ range (n - p), g (p + j) := by
    have key := sum_range_add g p (n - p)
    rwa [show p + (n - p) = n from Nat.add_sub_cancel' (show p ≤ n from by omega)] at key
  have s2 : ∑ j ∈ range (n - p), g (p + j) =
      (∑ j ∈ range d, g (p + j)) + ∑ j ∈ range (n - p - d), g (p + d + j) := by
    have key := sum_range_add (f := fun k : ℕ => g (p + k)) d (n - p - d)
    rw [show d + (n - p - d) = n - p from by omega] at key
    refine key.trans ?_
    simp only [Nat.add_assoc]
  rw [s1, s2, ← add_assoc]

/-- Splitting a double sum over the blocks `(p, d)` (start and length) of a word of length
`l + 1 + n` at its position `l`.  When the summand vanishes on blocks running past the end of the
word, the sum is the sum over the blocks containing position `l`, those ending before it, and
those starting after it.  The blocks containing position `l` are indexed by their start `j ≤ l`
and the number `k ≤ n` of their letters after position `l`. -/
theorem sum_sum_range_split_blocks {N : Type*} [AddCommMonoid N] (l n : ℕ) (g : ℕ → ℕ → N)
    (hg : ∀ p d, l + 1 + n < p + d → g p d = 0) :
    ∑ p ∈ range (l + 1 + n), ∑ d ∈ range (l + 1 + n + 1), g p d =
      (∑ k ∈ range (n + 1), ∑ j ∈ range (l + 1), g j (l - j + 1 + k) +
        ∑ p ∈ range (l + 1), ∑ d ∈ range (l + 1 + 1), if p + d ≤ l then g p d else 0) +
      ∑ p ∈ range n, ∑ d ∈ range (n + 1), g (l + 1 + p) d := by
  rw [sum_range_add, sum_comm (s := range (n + 1)), ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_range] at hp
    have h₁ : ∑ k ∈ range p, g p (l - p + 1 + (n + 1) + k) = 0 :=
      sum_eq_zero fun k _ ↦ hg p _ (by omega)
    have h₂ : ∑ k ∈ range (p + 1), (if p + (l - p + 1 + k) ≤ l then g p (l - p + 1 + k) else 0) =
        0 := sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
    have h₃ : ∑ d ∈ range (l - p + 1), (if p + d ≤ l then g p d else 0) =
        ∑ d ∈ range (l - p + 1), g p d :=
      sum_congr rfl fun d hd ↦ ite_eq_left (by rw [mem_range] at hd; omega)
    -- Cut the lengths of the blocks starting at `p` where they reach position `l` and the end.
    have hlen : l + 1 + n + 1 = (l - p + 1) + (n + 1) + p := by omega
    have hlen' : l + 1 + 1 = (l - p + 1) + (p + 1) := by omega
    rw [hlen, sum_range_add (fun d ↦ g p d) (l - p + 1 + (n + 1)) p,
      sum_range_add (fun d ↦ g p d) (l - p + 1) (n + 1), hlen',
      sum_range_add (fun d ↦ if p + d ≤ l then g p d else 0) (l - p + 1) (p + 1), h₁, h₂, h₃,
      add_zero, add_zero, add_comm]
  · refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_range] at hp
    have h₁ : ∑ k ∈ range (l + 1), g (l + 1 + p) (n + 1 + k) = 0 :=
      sum_eq_zero fun k _ ↦ hg _ _ (by omega)
    have hlen : l + 1 + n + 1 = (n + 1) + (l + 1) := by omega
    rw [hlen, sum_range_add (fun d ↦ g (l + 1 + p) d) (n + 1) (l + 1), h₁, add_zero]

/-! ### The two-step recurrence of the sums `∑_{i ≤ min j r} c^i a (j + r − 2i)` -/

/-- **A two-step recurrence for the sums `S j r = ∑_{i ≤ min j r} c^i a (j + r − 2i)`**:
`S (j+2) (r+1) + c · S j (r+1) = S (j+1) (r+2) + c · S (j+1) r`.

This is the identity the Fourier coefficients of the Hecke operators at a prime power satisfy
(`TauCeti/NumberTheory/ModularForms/HeckeSlash/Nebentypus/Prime/Power.lean`), with `a t` the
coefficient at `p^t m` and `c = χ(p) p^{k−1}`; the `min` is what makes it hold with no relation
between `j` and `r`. -/
theorem sum_range_min_add_two {R : Type*} [Semiring R] (a : ℕ → R) (c : R) (j r : ℕ) :
    (∑ i ∈ range (min (j + 2) (r + 1) + 1), c ^ i * a (j + 2 + (r + 1) - 2 * i)) +
        c * ∑ i ∈ range (min j (r + 1) + 1), c ^ i * a (j + (r + 1) - 2 * i) =
      (∑ i ∈ range (min (j + 1) (r + 2) + 1), c ^ i * a (j + 1 + (r + 2) - 2 * i)) +
        c * ∑ i ∈ range (min (j + 1) r + 1), c ^ i * a (j + 1 + r - 2 * i) := by
  -- every one of the four sums is a sum of `A i = c^i a (j + r + 3 − 2i)`, the two scalar
  -- multiples with the index shifted by one, and the upper limits pair up, so both sides are the
  -- same pair of sums with the `i = 0` term of one of them removed
  set A : ℕ → R := fun i ↦ c ^ i * a (j + r + 3 - 2 * i) with hA
  -- a sum whose index reads `t - 2 i` with `t = j + r + 3` is a sum of `A`
  have eA : ∀ t n : ℕ, t = j + r + 3 →
      ∑ i ∈ range n, c ^ i * a (t - 2 * i) = ∑ i ∈ range n, A i := by
    rintro t n rfl
    rfl
  -- a scalar multiple of such a sum with `t + 2 = j + r + 3` is a sum of `A` shifted by one
  have eshift : ∀ t n : ℕ, t + 2 = j + r + 3 →
      c * ∑ i ∈ range n, c ^ i * a (t - 2 * i) = ∑ i ∈ range n, A (i + 1) := by
    intro t n ht
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hidx : j + r + 3 - 2 * (i + 1) = t - 2 * i := by omega
    simp only [hA]
    rw [hidx, ← mul_assoc, ← pow_succ']
  -- and a shifted sum is the unshifted one without its `i = 0` term
  have hsh : ∀ n : ℕ, ∑ i ∈ range n, A (i + 1) + A 0 = ∑ i ∈ range (n + 1), A i := fun n ↦
    (sum_range_succ' A n).symm
  have hmin₁ : min j (r + 1) + 1 + 1 = min (j + 1) (r + 2) + 1 := by omega
  have hmin₂ : min (j + 1) r + 1 + 1 = min (j + 2) (r + 1) + 1 := by omega
  rw [eA (j + 2 + (r + 1)) _ (by omega), eA (j + 1 + (r + 2)) _ (by omega),
    eshift (j + (r + 1)) _ (by omega), eshift (j + 1 + r) _ (by omega)]
  -- both sides become the same pair of sums of `A`, once the shifted ones absorb `A 0`
  have h₁ := hsh (min j (r + 1) + 1)
  have h₂ := hsh (min (j + 1) r + 1)
  rw [hmin₁] at h₁
  rw [hmin₂] at h₂
  -- no cancellation is needed: each unshifted sum is rewritten back into a shifted one plus `A 0`,
  -- after which the two sides differ only by the order of the summands
  rw [← h₁, ← h₂]
  abel

/-- **The base case of the two-step recurrence, at `j = 0`.** `S 0 (r+2) + c · S 0 r = S 1 (r+1)`
for `S j r = ∑_{i ≤ min j r} c^i a (j + r − 2i)`.

`sum_range_min_add_two` states the recurrence only from `j + 1` upwards — its second index is
`j + 1`, never `0` — so the degenerate case where the `min` pins two of the sums to a single term
is stated separately here. Together the two cover every `j`. -/
theorem sum_range_min_zero {R : Type*} [Semiring R] (a : ℕ → R) (c : R) (r : ℕ) :
    (∑ i ∈ range (min 0 (r + 2) + 1), c ^ i * a (0 + (r + 2) - 2 * i)) +
        c * ∑ i ∈ range (min 0 r + 1), c ^ i * a (0 + r - 2 * i) =
      ∑ i ∈ range (min 1 (r + 1) + 1), c ^ i * a (1 + (r + 1) - 2 * i) := by
  -- `min 0 _ = 0` pins the two sums on the left to their `i = 0` terms, and `min 1 (r+1) = 1`
  -- pins the one on the right to its `i = 0` and `i = 1` terms
  have hmin : min 1 (r + 1) + 1 = 2 := by omega
  have hidx : 1 + (r + 1) = r + 2 := by omega
  rw [hmin]
  simp [sum_range_succ, hidx]

/-- Twice the sum over pairs `i < j < k` is the square of the sum minus the sum of squares. -/
theorem two_mul_sum_range_pair {R : Type*} [CommRing R] (k : ℕ) (d : ℕ → R) :
    2 * ∑ j ∈ range k, ∑ i ∈ range j, d i * d j =
      (∑ i ∈ range k, d i) ^ 2 - ∑ i ∈ range k, d i ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, ← sum_mul, sum_range_succ d,
      sum_range_succ (fun i ↦ d i ^ 2)]
    ring

/-- **Horner recursion** for the convolution `V m = ∑ k ∈ range (m + 1), c k • a ^ (m - k)` of a
sequence of scalars with the powers of an element `a` of an algebra:
`V (m + 1) = c (m + 1) • 1 + a * V m`. -/
theorem sum_range_succ_smul_pow_sub {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (c : ℕ → R) (a : A) (m : ℕ) :
    ∑ k ∈ range (m + 1 + 1), c k • a ^ (m + 1 - k) =
      c (m + 1) • 1 + a * ∑ k ∈ range (m + 1), c k • a ^ (m - k) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_sum, add_comm]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_smul_comm, ← pow_succ', Nat.sub_add_comm (mem_range_succ_iff.mp hk)]

/-- **Horner recursion**, right-multiplication form: the convolution
`V m = ∑ k ∈ range (m + 1), c k • a ^ (m - k)` satisfies `V (m + 1) = c (m + 1) • 1 + V m * a`. -/
theorem sum_range_succ_smul_pow_sub' {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (c : ℕ → R) (a : A) (m : ℕ) :
    ∑ k ∈ range (m + 1 + 1), c k • a ^ (m + 1 - k) =
      c (m + 1) • 1 + (∑ k ∈ range (m + 1), c k • a ^ (m - k)) * a := by
  rw [sum_range_succ_smul_pow_sub, mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

/-- **Iterating a first-order recurrence.** If `a k * t (k + 1) = b k * t k` for every `k`, then
`a n ⋯ a (n + m - 1) · t (n + m) = b n ⋯ b (n + m - 1) · t n`. -/
theorem prod_range_mul_eq_prod_range_mul {M : Type*} [CommMonoid M] {a b t : ℕ → M}
    (h : ∀ k, a k * t (k + 1) = b k * t k) (n m : ℕ) :
    (∏ i ∈ range m, a (n + i)) * t (n + m) = (∏ i ∈ range m, b (n + i)) * t n := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [prod_range_succ, ← add_assoc]
    calc (∏ i ∈ range m, a (n + i)) * a (n + m) * t (n + m + 1)
        = (∏ i ∈ range m, a (n + i)) * (a (n + m) * t (n + m + 1)) := by ac_rfl
      _ = (∏ i ∈ range m, a (n + i)) * t (n + m) * b (n + m) := by rw [h]; ac_rfl
      _ = (∏ i ∈ range m, b (n + i)) * b (n + m) * t n := by rw [ih]; ac_rfl

end TauCeti

namespace Finset

/-- **Reordering a sum over the triples `k + i + j = r`.** Summing over `k ≤ r` and `i ≤ r - k`,
with `j = r - k - i`, gives the same as summing over the pairs `i + j ≤ r`, with
`k = r - (i + j)`. -/
theorem sum_range_sum_range_tsub_eq_sum_ite {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M)
    (r : ℕ) :
    ∑ k ∈ range (r + 1), ∑ i ∈ range (r - k + 1), F k i (r - k - i) =
      ∑ i ∈ range (r + 1), ∑ j ∈ range (r + 1),
        if i + j ≤ r then F (r - (i + j)) i j else 0 := by
  rw [← TauCeti.sum_range_triangle (r + 1) _ fun _ _ h ↦ ite_eq_right (by omega),
    ← sum_flip (fun k ↦ ∑ i ∈ range (r - k + 1), F k i (r - k - i))]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Nat.sub_sub_self (mem_range_succ_iff.1 hp)]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range] at hp hi
  rw [ite_eq_left (by omega), Nat.add_sub_cancel' (by omega)]

/-- **Splitting a double sum by the gap between the indices.** For every gap `N`, the double sum
`∑_{k, l < n} c k l` is the sum of the terms with `k + N < l`, those with `l + N < k`, and those
with `|k - l| ≤ N`. -/
theorem sum_range_sum_range_split_gap {M : Type*} [AddCommMonoid M] (N n : ℕ)
    (c : ℕ → ℕ → M) :
    ∑ k ∈ range n, ∑ l ∈ range n, c k l =
      ∑ l ∈ range n, ∑ k ∈ range (l - N), c k l + ∑ k ∈ range n, ∑ l ∈ range (k - N), c k l +
        ∑ k ∈ range n, ∑ l ∈ (range n).filter (fun l ↦ l ≤ k + N ∧ k ≤ l + N), c k l := by
  have hsplit : ∀ k ∈ range n, ∑ l ∈ range n, c k l =
      ∑ l ∈ (range n).filter (fun l ↦ k + N < l), c k l + ∑ l ∈ range (k - N), c k l +
        ∑ l ∈ (range n).filter (fun l ↦ l ≤ k + N ∧ k ≤ l + N), c k l := fun k hk ↦ by
    rw [mem_range] at hk
    rw [← sum_filter_add_sum_filter_not (range n) (fun l ↦ k + N < l),
      ← sum_filter_add_sum_filter_not ((range n).filter fun l ↦ ¬k + N < l) (fun l ↦ l + N < k),
      ← add_assoc]
    congr 1
    · congr 1
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [mem_filter, mem_range]
      omega
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [mem_filter, mem_range]
      omega
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
  congr 2
  refine sum_comm' fun k l ↦ ?_
  simp only [mem_range, mem_filter]
  omega

/-- **Exchanging the order of a triangular double sum.** Summing over `s ≤ n` and `k ≤ s` gives
the same as summing over `k ≤ n` and `j ≤ n - k`, with `s = k + j`. -/
theorem sum_range_succ_sum_range_succ_comm {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ s ∈ range (n + 1), ∑ k ∈ range (s + 1), f s k =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), f (k + j) k := by
  calc _ = ∑ s ∈ range (n + 1), ∑ k ∈ range (s + 1), f (k + (s - k)) k :=
        sum_congr rfl fun s _ => sum_congr rfl fun k hk => by
          rw [Nat.add_sub_cancel' (mem_range_succ_iff.mp hk)]
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - k), f (k + j) k :=
        sum_range_diag_flip (n + 1) fun k j => f (k + j) k
    _ = _ := sum_congr rfl fun k hk => by
        rw [Nat.sub_add_comm (mem_range_succ_iff.mp hk)]

/-- **Exchanging the order of two triangular double sums at once.** In the first pair of indices,
summing over `s ≤ n` and `k ≤ s` gives the same as summing over `k ≤ n` and `j ≤ n - k`, with
`s = k + j`; in the second pair, summing over `q ≤ t` and `r ≤ t - q` gives the same as summing over
`v ≤ t` and `q ≤ v`, with `r = v - q`. This is how a composite of maps whose inputs are split on
two sides at once is regrouped. -/
theorem sum_range_succ_sum_range_succ_sum_range_succ_sum_range_succ_comm {M : Type*}
    [AddCommMonoid M] (n t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ s ∈ range (n + 1), ∑ q ∈ range (t + 1), ∑ k ∈ range (s + 1), ∑ r ∈ range (t - q + 1),
        f s q k r =
      ∑ k ∈ range (n + 1), ∑ v ∈ range (t + 1), ∑ j ∈ range (n - k + 1), ∑ q ∈ range (v + 1),
        f (k + j) q k (v - q) := by
  calc _ = ∑ s ∈ range (n + 1), ∑ k ∈ range (s + 1), ∑ q ∈ range (t + 1),
        ∑ r ∈ range (t - q + 1), f s q k r := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), ∑ q ∈ range (t + 1),
        ∑ r ∈ range (t - q + 1), f (k + j) q k r := sum_range_succ_sum_range_succ_comm n _
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), ∑ v ∈ range (t + 1),
        ∑ q ∈ range (v + 1), f (k + j) q k (v - q) :=
        sum_congr rfl fun k _ => sum_congr rfl fun j _ => by
          have h := sum_range_succ_sum_range_succ_comm t fun v q => f (k + j) q k (v - q)
          simp only [Nat.add_sub_cancel_left] at h
          exact h.symm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- **Pairwise differences over a triangle.** Summing `aᵢ - aⱼ` over the pairs `j < i < n` weights
`aᵢ` by the number `i` of indices below it minus the number `n - 1 - i` above it. -/
theorem sum_range_sum_range_sub_eq_sum_range_mul {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range i, (a i - a j) = ∑ i ∈ range n, (2 * (i : R) + 1 - n) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : ∑ i ∈ range n, (2 * (i : R) + 1 - ↑(n + 1)) * a i =
        ∑ i ∈ range n, (2 * (i : R) + 1 - n) * a i - ∑ i ∈ range n, a i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    rw [sum_range_succ, ih, sum_range_succ, hshift, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    ring

/-- **Shifting both indices of a triangular double sum.** Over the pairs `j < i ≤ n + 1`, the
shifted triangle `1 ≤ j < i ≤ n + 1` misses the pairs `(0, i)` with `1 ≤ i ≤ n` and the triangle
`j < i ≤ n` misses the pairs `(j, n + 1)` with `1 ≤ j ≤ n`; both miss `(0, n + 1)`. -/
theorem sum_range_succ_sum_range_add_one_add_one_add_sum_range {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → M) (n : ℕ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range i, G (i + 1) (j + 1) + ∑ i ∈ range n, G (i + 1) 0 =
      ∑ i ∈ range (n + 1), ∑ j ∈ range i, G i j + ∑ i ∈ range n, G (n + 1) (i + 1) := by
  rw [sum_range_succ (fun i => ∑ j ∈ range i, G (i + 1) (j + 1)),
    sum_range_succ' (fun i => ∑ j ∈ range i, G i j),
    sum_congr rfl fun i _ => sum_range_succ' (fun j => G (i + 1) j) i, sum_add_distrib]
  simp only [range_zero, sum_empty, add_zero]
  abel

/-- **Splitting a double sum by the position of the inner index relative to the outer one.** In
the double sum of `c j k` over `j ≤ p` and `k < p`, the terms with `k < j` are collected at
`i = j - 1`, so they appear as `c (i + 1) k` with `k ≤ i`; those with `k ≥ j` are collected at
`i = j`, as `c i i` and `c i (i + 1 + t)`. -/
theorem sum_range_succ_sum_range {M : Type*} [AddCommMonoid M] (c : ℕ → ℕ → M) (p : ℕ) :
    ∑ i ∈ range (p + 1), ∑ k ∈ range p, c i k =
      ∑ i ∈ range p, (∑ k ∈ range i, c (i + 1) k + c (i + 1) i + c i i +
        ∑ t ∈ range (p - 1 - i), c i (i + 1 + t)) := by
  rw [sum_congr rfl fun i hi ↦ sum_range_eq_sum_add_sum_sub (c i) (mem_range_succ_iff.1 hi),
    sum_add_distrib, sum_range_succ' (fun i ↦ ∑ k ∈ range i, c i k),
    sum_range_succ (fun i ↦ ∑ t ∈ range (p - i), c i (i + t))]
  simp only [range_zero, sum_empty, add_zero, Nat.sub_self, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_range_succ, show p - i = (p - 1 - i) + 1 by have := mem_range.1 hi; omega,
    sum_range_succ']
  simp only [add_zero, add_assoc, add_comm 1]
  abel

/-- **The Clebsch–Gordan rearrangement of a rectangle.** The pairs `(p, q)` with `p ≤ m` and
`q ≤ n` split into `min m n + 1` hooks, on the `j`-th of which `p + q` takes every value from `j` to
`m + n - j` once. So a double product of `f (p + q)` over the rectangle is a product over these
strings of values. -/
@[to_additive /-- **The Clebsch–Gordan rearrangement of a rectangle.** The pairs `(p, q)` with
`p ≤ m` and `q ≤ n` split into `min m n + 1` hooks, on the `j`-th of which `p + q` takes every value
from `j` to `m + n - j` once. So a double sum of `f (p + q)` over the rectangle is a sum over these
strings of values. -/]
theorem prod_range_prod_range_add {M : Type*} [CommMonoid M] (f : ℕ → M)
    (m n : ℕ) :
    ∏ p ∈ range (m + 1), ∏ q ∈ range (n + 1), f (p + q) =
      ∏ j ∈ range (min m n + 1), ∏ l ∈ range (m + n - 2 * j + 1), f (j + l) := by
  induction m generalizing n f with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      -- Split off the pairs with `q = 0` or `p = m + 1`, on which `p + q` takes each value once.
      have h : m + 1 + (n + 1) + 1 = m + 1 + 1 + (n + 1) := by omega
      have hr : ∏ j ∈ range (min m n + 1), ∏ l ∈ range (m + 1 + (n + 1) - 2 * (j + 1) + 1),
          f (j + 1 + l) =
          ∏ p ∈ range (m + 1), ∏ q ∈ range (n + 1), f (p + q + 1) := by
        rw [ih (fun s ↦ f (s + 1))]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [show m + 1 + (n + 1) - 2 * (j + 1) = m + n - 2 * j by omega]
        exact prod_congr rfl fun l _ ↦ by rw [Nat.add_right_comm]
      rw [Nat.add_min_add_right, prod_range_succ' _ (min m n + 1), hr, Nat.mul_zero, Nat.sub_zero,
        h, prod_range_add _ (m + 1 + 1)]
      simp only [prod_range_succ' _ (n + 1), prod_mul_distrib, ← Nat.add_assoc, Nat.add_zero,
        Nat.zero_add]
      rw [prod_range_succ (fun p ↦ ∏ q ∈ range (n + 1), f (p + q + 1)), mul_assoc,
        mul_comm (∏ q ∈ range (n + 1), f (m + 1 + q + 1))]
      simp only [Nat.add_right_comm _ 1]

/-- **The Clebsch–Gordan rearrangement of a triangle.** The pairs `p < q` with `q ≤ n` split into
`(n + 1) / 2` hooks, on the `i`-th of which `p + q` takes every value from `2 i + 1` to
`2 n - 2 i - 1` once. So a double product of `f (p + q)` over these pairs is a product over these
strings of values. -/
@[to_additive /-- **The Clebsch–Gordan rearrangement of a triangle.** The pairs `p < q` with `q ≤ n`
split into `(n + 1) / 2` hooks, on the `i`-th of which `p + q` takes every value from `2 i + 1` to
`2 n - 2 i - 1` once. So a double sum of `f (p + q)` over these pairs is a sum over these strings of
values. -/]
theorem prod_range_prod_range_self_add {M : Type*} [CommMonoid M] (f : ℕ → M)
    (n : ℕ) :
    ∏ q ∈ range (n + 1), ∏ p ∈ range q, f (p + q) =
      ∏ i ∈ range ((n + 1) / 2), ∏ l ∈ range (2 * (n - 1 - 2 * i) + 1), f (2 * i + 1 + l) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one => simp [prod_range_succ]
  | more n ih _ =>
    -- Split off the pairs with `p = 0` or `q = n + 2`, on which `p + q` takes each value once.
    have hr : ∏ i ∈ range ((n + 1) / 2),
        ∏ l ∈ range (2 * (n + 2 - 1 - 2 * (i + 1)) + 1), f (2 * (i + 1) + 1 + l) =
        ∏ q ∈ range (n + 1), ∏ p ∈ range q, f (p + q + 2) := by
      rw [ih (fun s ↦ f (s + 2))]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [show n + 2 - 1 - 2 * (i + 1) = n - 1 - 2 * i by omega]
      exact prod_congr rfl fun l _ ↦ congrArg f (by omega)
    have hl : ∏ l ∈ range (2 * (n + 2 - 1 - 2 * 0) + 1), f (2 * 0 + 1 + l) =
        (∏ q ∈ range (n + 1), f (0 + (q + 1))) * ∏ p ∈ range (n + 2), f (p + (n + 2)) := by
      rw [show 2 * (n + 2 - 1 - 2 * 0) + 1 = n + 1 + (n + 2) by omega, prod_range_add]
      exact congrArg₂ (· * ·) (prod_congr rfl fun l _ ↦ congrArg f (by omega))
        (prod_congr rfl fun l _ ↦ congrArg f (by omega))
    rw [show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, prod_range_succ' _ ((n + 1) / 2), hr, hl,
      prod_range_succ _ (n + 2), prod_range_succ' _ (n + 1), prod_range_zero, mul_one,
      ← mul_assoc, ← prod_mul_distrib]
    refine congrArg (· * _) (prod_congr rfl fun q _ ↦ ?_)
    rw [prod_range_succ']
    exact congrArg (· * _) (prod_congr rfl fun p _ ↦ congrArg f (by omega))

end Finset
