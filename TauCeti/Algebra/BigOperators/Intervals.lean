/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Sums over intervals of natural numbers and integers

A sum `∑ k ∈ Ico m (n + 1), f k` whose summands split as `f m = β m`, `f n = γ n`, and
`f k = γ k + β k` for `m < k < n` regroups as the sum over `m ≤ k < n` of the adjacent pairs
`β k + γ (k + 1)`. The codomain is any additive commutative monoid. In a not necessarily
associative ring, a constant summed over the `n - 2` indices `1 ≤ k < n - 1` is `(n - 2)` times it.
For an integer interval `[-a, b]` with `a, b : ℕ`, adding the term `F 0` to
`∑ i ∈ Icc (-(a : ℤ)) b, F i` splits the sum into the nonnegative part `∑ j ∈ range (b + 1), F j`
and the nonpositive part `∑ j ∈ range (a + 1), F (-(j : ℤ))`. The centred interval `[-n, n]`
reindexes as `range (2 n + 1)` shifted by `-n`. In a ring, the partial sums
`∑_{1 ≤ k ≤ n} (-1) ^ (k + 1)` of the alternating sequence `1, -1, 1, …` are `0` or `1`.
The sum of squares `∑_{r < n} r ^ 2 = n (n - 1) (2 n - 1) / 6` holds in `ℕ`, and with the
denominator cleared it holds in any ring, as does Gauss's sum `2 ∑_{r < n} r = n (n - 1)`.
Shifted by one, `6 ∑_{j < n} (j + 1) ^ 2 = n (n + 1) (2 n + 1)` holds in any semiring.
Read backwards, `∑_{j < n} (n - j) = n (n + 1) / 2` in `ℕ`.
Counted with sign, the integers between `0` and any `k : ℤ` sum to `k (k - 1) / 2`, the signed
form of Gauss's sum; more generally, the signed partial sums of a sequence indexed by `ℤ` form its
discrete primitive vanishing at `0`. Likewise, the signed sums of `k - j`, `j ^ 2`, and
`j (k - j)` between `0` and `k` equal `k (k + 1) / 2`, `k (k - 1) (2 k - 1) / 6`, and
`(k ^ 3 - k) / 6`. Grouping `i < n` into blocks of length `H`, the quotients `i / H` sum to
`H (q choose 2) + ρ q` for `n = H q + ρ` with `ρ < H`, so that `n (n - H) ≤ 2 H ∑_{i < n} i / H`
for `0 < H`.
A sum over `Icc 0 N` of a sequence vanishing at `0` is its sum over `Icc 1 N`.
A property of the tail sums `∑_{j ≤ i < L} fᵢ` follows by descending induction on `j`
(`Finset.sum_Ico_decreasingInduction`).
For a sequence `N` symmetric on `0, …, R` and `k ≤ R + 1`,
`Finset.sum_range_center_eq_sum_Icc_of_symmetric` identifies the sum of the `k` consecutive terms
starting at `(R + 1 - k) / 2` with `∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2)`.
A window sum `∑_{j - L ≤ k < j + L} f k` is the sum over `d < 2 L` of the shifts of `f` that read
`f` at `j + d - L` where this index is defined, and vanish otherwise.
Grouping the pairs `j, k < H` by their integer difference, `∑_{j, k < H} A (k - j)` counts the
lag `0` `H` times and each lag `h ≥ 1` `H - h` times together with `-h`. The sum of `f` over the
integers of `s` in the window `(m - H, m]` is a sum over the `H` shifts `m - j` of the zero
extension of `f` off `s`.
For naturals `N` and `K`, writing the weight `⌊K N / n⌋` of `∑_{N < n ≤ K N} ⌊K N / n⌋ f(n)` as the
number of `1 ≤ j < K` with `n ≤ K N / j` and swapping the sums gives
`∑_{1 ≤ j < K} ∑_{N < n ≤ K N / j} f(n)`.
For `0 < n ≤ H`, each distance `k = |n - n'|` with `0 < n' ≤ H` lies in `[0, H)` and is taken
by at most two `n'`, so `∑_{0 < n' ≤ H} w(|n - n'|) ≤ 2 w(0) + 2 ∑_{1 ≤ k ≤ H} w(k)` for `w ≥ 0`.
A sum over `U < m ≤ 2 ^ J U` is the sum of its dyadic blocks `2 ^ j U < m ≤ 2 · 2 ^ j U`,
`j < J`. The dyadic block `[2^k, 2^{k+1})` has `2^k` elements.
In any locally finite linear order, such as `ℤ`, the products over the consecutive intervals
`(a, b]` and `(b, c]` combine into the product over `(a, c]`.
For `x : ℤ → G` in an additive commutative group, the backward differences `x j - x (j - 1)`
over `a < j ≤ b` telescope to `x b - x a`; cut off after time `k`, they telescope to
`x m - x a` with `m` the clamp of `k` to `[a, b]`.
Products over the symmetric integer interval `[-N, N]` and over `[1 - N, N]`, which is symmetric
about `1 / 2`, regroup into the pairs of indices exchanged by the symmetry, in any commutative
monoid.

## Main results

* `Finset.sum_Ioc_two_pow_mul_eq_sum_range`: the dyadic decomposition of a sum over
  `U < m ≤ 2 ^ J U`.
* `Finset.prod_Ioo_eq_prod_Ioc_of_forall_eq_one`, `Finset.sum_Ioo_eq_sum_Ioc_of_forall_eq_zero`: for
  `m < n`, the product (sum) over `(p, n)` is the one over `(p, m]` if the factors (terms) at
  `m < i < n` are trivial.
* `Nat.card_Ico_two_pow`: the dyadic block `[2^k, 2^{k+1})` has `2^k` elements, as does its
  shift `[2^k - 1, 2^{k+1} - 1)` (`Nat.card_Ico_two_pow_sub_one`).
* `Finset.prod_Ioc_eq_prod_range`, `Finset.sum_Ioc_eq_sum_range`: a product or sum over a natural
  interval `(m, n]` as one over `range (n - m)` shifted by `m + 1`.

* `Finset.sum_range_sum_range_ite_int_sub_eq_nsmul`: pairs `i, j < N` with integer difference
  `k` contribute `N - k.natAbs` copies of a fixed element of an additive commutative monoid.
* `Finset.sum_range_sum_range_int_sub_eq`: the double sum `∑_{j, k < H} A (k - j)` is
  `H • A 0` plus `∑_{1 ≤ h < H} (H - h) • (A h + A (-h))`.
* `Finset.sum_inter_Ioc_eq_sum_range`: the sum of `f` over `s ∩ (m - H, m]` is the sum over
  `j < H` of the zero extension of `f` off `s` at `m - j`.

* `Finset.sum_Ico_eq_sum_Ico_add`: the regrouping of `∑ k ∈ Ico m (n + 1), f k` into the pairs
  `β k + γ (k + 1)`.
* `Finset.sum_Ico_one_sub_one_const`: `∑ _k ∈ Ico 1 (n - 1), c = (n - 2) * c` for `2 ≤ n`.
* `Finset.sum_Icc_eq_add_sum_range`: `(∑ i ∈ Icc (-(a : ℤ)) b, F i) + F 0` equals the sum of `F j`
  over `j ∈ range (b + 1)` plus the sum of `F (-(j : ℤ))` over `j ∈ range (a + 1)`.
* `Finset.sum_Ico_neg_zero_eq_sum_range`: reindex the sum over `-a ≤ j < 0` by
  `k < a`, with summand `F (-(k : ℤ) - 1)`.
* `Finset.prod_Ioc_sub_eq_prod_range`, `Finset.sum_Ioc_sub_eq_sum_range`: the product (sum) of
  `F j` over `c - a < j ≤ c` is the product (sum) of `F (c - k)` over `k < a`.
* `Finset.prod_Ioc_add_eq_prod_range`, `Finset.sum_Ioc_add_eq_sum_range`: the product (sum) of
  `F j` over `c < j ≤ c + b` is the product (sum) of `F (c + k + 1)` over `k < b`.
* `Finset.prod_Ioc_zero_eq_prod_range`, `Finset.sum_Ioc_zero_eq_sum_range`: the case `c = 0`, the
  product (sum) of `F j` over `0 < j ≤ b` is the product (sum) of `F (k + 1)` over `k < b`.
* `Finset.sum_Icc_neg_natCast_eq_sum_range`: the sum of `F j` over `-n ≤ j ≤ n` is the sum of
  `F (k - n)` over `k < 2 n + 1`.
* `Finset.sum_Icc_neg_eq_sum_fin`, `Finset.sum_Ico_int_add_eq_sum_range`, and
  `Finset.sum_fin_ite_sub_eq_sum_range`: reindex symmetric integer intervals `[-K, K]` by
  `Fin (2 * K + 1)`, shifted integer intervals `[M, M + H)` by `range H`, and zero-padded
  windows `[L, L + H)` inside `Fin D`.
* `Finset.sum_range_natCast_mul_two`, `Finset.sum_range_id_sq_mul_six`, `Finset.sum_range_id_sq`,
  `Finset.sum_range_natCast_sq_mul_six`: Gauss's sum in a ring and the sum of squares below `n`.
* `Finset.sum_range_natCast_add_one_sq_mul_six`: the sum of the squares of `1, …, n` in a
  semiring.
* `Nat.sum_Icc_two_two_mul_sub_two`: `∑ k ∈ Icc 2 m, (2 * k - 2) = m * (m - 1)`.
* `Finset.sum_range_div`: `∑ i < n, i / H = H (q choose 2) + ρ q` with `q = n / H`, `ρ = n % H`.
* `Finset.mul_sub_le_two_mul_mul_sum_range_div`: `L (L - h) ≤ 2 h ∑ i ∈ range L, i / h` for
  `0 < h`.
* `Finset.sum_range_sub_mul_two`: twice the sum of `r + 1 - j` over `j < e` is `e (2 r + 3 - e)`.
* `Finset.sum_range_sub_id`: the sum of `n - j` over `j < n` is `n (n + 1) / 2`.
* `Finset.sum_Icc_neg_one_pow_add_one`: `∑ k ∈ Icc 1 n, (-1) ^ (k + 1)` is `0` for even `n` and
  `1` for odd `n`.
* `Finset.sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero`: the signed partial sums
  `∑_{0 ≤ j < i} a j - ∑_{i ≤ j < 0} a j` of a sequence `a : ℤ → M` increase by `a i` from `i` to
  `i + 1`.
* `Finset.two_mul_sum_Ico_zero_sub_sum_Ico_zero`: twice `∑_{0 ≤ j < k} j - ∑_{k ≤ j < 0} j` is
  `k (k - 1)` for every `k : ℤ`.
* `Finset.two_mul_sum_Ico_zero_of_nonneg`: its unsigned case `2 ∑_{0 ≤ j < k} j = k (k - 1)` for
  `0 ≤ k`.
* `Finset.card_Ico_sub_card_Ico`,
  `Finset.two_mul_sum_Ico_zero_sub_sub_sum_Ico_zero_sub`,
  `Finset.six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq`,
  `Finset.six_mul_sum_Ico_zero_mul_sub_sub_sum_Ico_zero_mul_sub`: signed cardinality and signed
  sums of `k - j`, `j ^ 2`, and `j (k - j)` between `0` and `k : ℤ`, with denominators cleared.
* `Finset.prod_range_pow_eq_mul_prod_inv`, `Finset.sum_range_pow_eq_add_sum_inv`: pair powers
  with their inverses in a product or sum over an odd cycle.
* `Finset.prod_Icc_one_eq_prod_range`, `Finset.sum_Icc_one_eq_sum_range`: a product or sum over
  `Icc 1 k` as one over `range k` of the shifted factors.
* `Finset.sum_Icc_zero_eq_sum_Icc_one`: a sum over `Icc 0 N` of a sequence vanishing at `0` is
  its sum over `Icc 1 N`.
* `Finset.sum_Ico_sub_add_eq_sum_range_indicator`: a window sum `∑_{j - L ≤ k < j + L} f k` as the
  sum of `2 L` shifts of `f`.
* `Finset.prod_Ico_mul_mul_endpoints`, `Finset.sum_Ico_add_add_endpoints`: trapezoidal pairing of
  adjacent products or sums over `Ico a n` (`a ≤ n` in `ℤ`) with the two endpoints.
* `Finset.sum_Ioc_div_smul_eq_sum_Ico_sum_Ioc`:
  `∑_{N < n ≤ K N} ⌊K N / n⌋ f(n) = ∑_{1 ≤ j < K} ∑_{N < n ≤ K N / j} f(n)`.
* `Finset.sum_Ioc_dist_le`: `∑_{0 < n' ≤ H} w(|n - n'|) ≤ 2 w(0) + 2 ∑_{1 ≤ k ≤ H} w(k)` for
  `0 < n ≤ H` and nonnegative `w`.
* `Finset.sum_Ioc_ite_le_eq_sub`:
  `∑ t ∈ Finset.Ioc a b, (if t ≤ c then (1 : R) else 0) = (c : R) - a` for `a ≤ c ≤ b`.
* `Finset.prod_Icc_succ_bot`: the product over `Icc a (b + 1)` in `ℕ` is `f a` times the shifted
  product `∏_{a ≤ k ≤ b} f (k + 1)`; the bottom counterpart of Mathlib's `Finset.prod_Icc_succ_top`.
* `Finset.sum_Ioc_add_sum_Ioc`: for `a ≤ b ≤ c` in a locally finite linear order, the sums over
  the adjacent intervals `(a, b]` and `(b, c]` add up to the sum over `(a, c]`, extending Mathlib's
  `Finset.sum_Ioc_consecutive` beyond `ℕ`.
* `Finset.sum_Ioc_sub_sub_one`: the backward differences `x j - x (j - 1)` of `x : ℤ → G` over
  `a < j ≤ b` telescope to `x b - x a`, the integer-indexed counterpart of Mathlib's
  `Finset.sum_Ico_sub`.
* `Finset.sum_Ico_zsmul_sub_add_one`: summation by parts against the identity of `ℤ`,
  `∑_{a ≤ i < b} i • (f i - f (i + 1)) = a • f a + ∑_{a < i ≤ b} f i - b • f b`.
* `Finset.sum_Ioc_ite_forall_Ico_eq_sub`: summing the increments `x j - x (j - 1)` over `(k, n]`
  for as long as a predicate has held since `k` telescopes to `x m - x k`, where `m` is the first
  index at which it fails, or `n`.
* `Finset.sum_Ioc_ite_le_sub_sub_one`: the increments `x j - x (j - 1)` over `(a, b]`, cut off
  after time `k`, telescope to `x m - x a`, where `m` is `k` clamped to `[a, b]`.
* `Finset.prod_Icc_neg_natCast_succ`, `Finset.prod_Icc_one_sub_natCast_succ`: enlarging `N` by one
  multiplies the product over `Icc (-(N : ℤ)) N`, resp. `Icc (1 - (N : ℤ)) N`, by the two new
  factors.
* `Finset.prod_Icc_neg_natCast_eq_mul_prod_range`: the product over `Icc (-(N : ℤ)) N` is `f 0`
  times the product over `k < N` of the pairs `f (-(k + 1)) * f (k + 1)`.
* `Finset.sum_Icc_neg_natCast_mul_intCast_pos`: `∑ n ∈ Icc (-(N : ℤ)) N, D n * n` is positive if
  `D (-n) ≤ D n` for `0 < n ≤ N`, with strict inequality for some `n`.
* `Finset.prod_Icc_one_sub_natCast_eq_prod_range`: the product over `Icc (1 - (N : ℤ)) N` is the
  product over `k < N` of the pairs `f (-k) * f (k + 1)`.
* `Finset.prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub`: the product over `Icc (-(N : ℤ)) N` is
  `f (-N)` times the product over `Icc (1 - (N : ℤ)) N`.
* `Finset.sum_Ioo_sub_add_sum_Ioo`: reflecting the upper tail `(i, n)` of `(0, n)` complements the
  reflected upper tail `(n - 1 - i, n)`.
-/

public section

namespace Finset

/-- Reindex the product over a natural interval `(m, n]` as a product starting at `m + 1`. -/
@[to_additive
  /-- Reindex the sum over a natural interval `(m, n]` as a sum starting at `m + 1`. -/]
theorem prod_Ioc_eq_prod_range {A : Type*} [CommMonoid A] (m n : ℕ) (f : ℕ → A) :
    ∏ i ∈ Ioc m n, f i = ∏ i ∈ range (n - m), f (m + 1 + i) := by
  rw [← Ico_add_one_add_one_eq_Ioc, prod_Ico_eq_prod_range, Nat.add_sub_add_right]

/-- A product over `Icc 1 k` is the product over `range k` of the shifted factors. -/
@[to_additive sum_Icc_one_eq_sum_range
  /-- A sum over `Icc 1 k` is the sum over `range k` of the shifted terms. -/]
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ j ∈ Icc 1 k, g j = ∏ j ∈ range k, g (j + 1) := by
  simpa only [← Icc_add_one_left_eq_Ioc, zero_add, Nat.sub_zero, Nat.add_comm 1] using
    prod_Ioc_eq_prod_range 0 k g

/-- Multiply over an odd cycle of powers by pairing opposite exponents. -/
@[to_additive (dont_translate := G) sum_range_pow_eq_add_sum_inv
  /-- Sum over an odd cycle of powers by pairing opposite exponents. -/]
theorem prod_range_pow_eq_mul_prod_inv {G M : Type*} [DivisionMonoid G] [CommMonoid M]
    {ζ : G} {m : ℕ} (hζ : ζ ^ (2 * m + 1) = 1) (f : G → M) :
    ∏ j ∈ range (2 * m + 1), f (ζ ^ j) =
      f 1 * ∏ k ∈ Icc 1 m, f (ζ ^ k) * f (ζ ^ k)⁻¹ := by
  calc
    _ = f 1 * ∏ i ∈ range (m + m), f (ζ ^ (i + 1)) := by
      rw [prod_range_succ', pow_zero, mul_comm, two_mul]
    _ = f 1 * ∏ i ∈ range m, f (ζ ^ (i + 1)) * f (ζ ^ (m + m - i)) := by
      rw [prod_range_add, prod_mul_distrib,
        prod_range_add_sub_eq (fun j ↦ f (ζ ^ j))]
    _ = _ := by
      rw [prod_Icc_one_eq_prod_range]
      refine congrArg (f 1 * ·) (prod_congr rfl fun i hi ↦ ?_)
      have hinv : (ζ ^ (i + 1))⁻¹ = ζ ^ (m + m - i) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, show i + 1 + (m + m - i) = 2 * m + 1 by simp at hi; omega, hζ]
      rw [hinv]

/-- For a sequence symmetric on `0, …, R`, the sum of its central `k` terms equals
the sum obtained by reading from the middle outwards, using the lower index of each
reflected pair for both terms. -/
theorem sum_range_center_eq_sum_Icc_of_symmetric {M : Type*} [AddCommMonoid M] {R k : ℕ}
    (N : ℕ → M) (hs : ∀ i ≤ R, N (R - i) = N i)
    (hk : k ≤ R + 1) :
    ∑ t ∈ range k, N ((R + 1 - k) / 2 + t) = ∑ j ∈ Icc 1 k, N ((R + 1 - j) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ← ih (by omega)]
    by_cases h : (R + 1 - (k + 1)) / 2 = (R + 1 - k) / 2
    · have he : (R + 1 - k) / 2 + k = R - (R + 1 - k) / 2 := by omega
      rw [sum_range_succ, h, he, hs _ (by omega)]
    · rw [sum_range_succ', Nat.add_zero]
      congr 1
      exact sum_congr rfl fun t _ ↦ congrArg N (by omega)

/-- **Dyadic decomposition.** A sum over `U < m ≤ 2 ^ J U` is the sum of its dyadic blocks
`2 ^ j U < m ≤ 2 · 2 ^ j U` for `j < J`. -/
theorem sum_Ioc_two_pow_mul_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (U J : ℕ) :
    ∑ m ∈ Ioc U (2 ^ J * U), f m =
      ∑ j ∈ range J, ∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left U (by positivity))
      (by omega), pow_succ, mul_comm _ 2, mul_assoc]

/-- Counting pairs of natural numbers below `N` with prescribed integer difference, with
one copy of `c` for each pair. There are `N - |k|` such pairs, truncated to zero. -/
theorem sum_range_sum_range_ite_int_sub_eq_nsmul {M : Type*} [AddCommMonoid M]
    (N : ℕ) (k : ℤ) (c : M) :
    (∑ i ∈ range N, ∑ j ∈ range N, if (i : ℤ) - j = k then c else 0) =
      (N - k.natAbs) • c := by
  have hnat (m : ℕ) :
      (∑ i ∈ range N, ∑ j ∈ range N, if (i : ℤ) - j = (m : ℤ) then c else 0) =
        (N - m) • c := by
    have hi (i : ℕ) (hi : i ∈ range N) :
        (∑ j ∈ range N, if (i : ℤ) - j = (m : ℤ) then c else 0) =
          if m ≤ i then c else 0 := by
      by_cases hmi : m ≤ i
      · rw [ite_eq_left hmi, sum_eq_single (i - m)]
        · rw [ite_eq_left (by omega)]
        · intro j _hj hne
          rw [ite_eq_right (by omega)]
        · intro hnot
          exact (hnot (mem_range.mpr
            (lt_of_le_of_lt (Nat.sub_le i m) (mem_range.mp hi)))).elim
      · rw [ite_eq_right hmi]
        apply sum_eq_zero
        intro j _
        rw [ite_eq_right (by omega)]
    rw [sum_congr rfl hi, ← sum_filter, sum_const]
    have hs : (range N).filter (m ≤ ·) = Ico m N := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hs, Nat.card_Ico]
  rcases k.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · simpa using hnat m
  · rw [sum_comm]
    have heq (i j : ℕ) : (i : ℤ) - j = -(m : ℤ) ↔ (j : ℤ) - i = (m : ℤ) := by omega
    simp_rw [heq]
    simpa using hnat m

/-- In the double sum `∑_{j, k < H} A (k - j)`, the lag `0` occurs `H` times and each lag `h ≥ 1`
occurs `H - h` times together with the opposite lag `-h`. -/
theorem sum_range_sum_range_int_sub_eq {M : Type*} [AddCommMonoid M] (A : ℤ → M) (H : ℕ) :
    ∑ j ∈ range H, ∑ k ∈ range H, A ((k : ℤ) - j) =
      H • A 0 + ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    -- The new row and the new column contribute the lags `h` and `-h` for `1 ≤ h ≤ H`.
    have hrow (g : ℤ → M) : ∑ j ∈ range H, g ((H : ℤ) - j) = ∑ h ∈ Ico 1 (H + 1), g h := by
      refine sum_nbij' (fun j ↦ H - j) (fun h ↦ H - h) ?_ ?_ ?_ ?_ ?_ <;>
        intro j hj <;> simp only [mem_range, mem_Ico] at hj ⊢ <;>
        first | omega | rw [Nat.cast_sub hj.le]
    have hcol : ∑ k ∈ range H, A ((k : ℤ) - H) = ∑ h ∈ Ico 1 (H + 1), A (-h) := by
      rw [← hrow fun h ↦ A (-h)]
      exact sum_congr rfl fun k _ ↦ by rw [neg_sub]
    have hweight : ∑ h ∈ Ico 1 (H + 1), (H - h) • (A h + A (-h)) =
        ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) := by
      refine (sum_subset (Ico_subset_Ico_right H.le_succ) fun h hh hh' ↦ ?_).symm
      simp only [mem_Ico] at hh hh'
      rw [show h = H by omega, Nat.sub_self, zero_nsmul]
    have hsplit : ∑ h ∈ Ico 1 (H + 1), (H + 1 - h) • (A h + A (-h)) =
        ∑ h ∈ Ico 1 H, (H - h) • (A h + A (-h)) + ∑ h ∈ Ico 1 (H + 1), (A h + A (-h)) := by
      rw [← hweight, ← sum_add_distrib]
      refine sum_congr rfl fun h hh ↦ ?_
      rw [show H + 1 - h = H - h + 1 by have := (mem_Ico.mp hh).2; omega, succ_nsmul]
    simp only [sum_range_succ, sum_add_distrib, hrow, hcol, sub_self, ih, hsplit, succ_nsmul]
    abel

/-- Reindexing a left-shifted integer interval: the product of `F j` over `c - a < j ≤ c` is the
product of `F (c - k)` over `k < a`. -/
@[to_additive /-- Reindexing a left-shifted integer interval: the sum of `F j` over `c - a < j ≤ c`
is the sum of `F (c - k)` over `k < a`. -/]
theorem prod_Ioc_sub_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (c : ℤ) (a : ℕ) :
    ∏ j ∈ Ioc (c - a) c, F j = ∏ k ∈ range a, F (c - k) := by
  rw [Int.Ioc_eq_finset_map, sub_sub_cancel, Int.toNat_natCast, prod_map, ← prod_range_reflect]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  congr 1
  omega

/-- The sum of `f` over the window `m - H < n ≤ m` intersected with `s`, written as a sum over the
`H` shifts `m - j`, `j < H`, of the zero extension of `f` off `s`. -/
theorem sum_inter_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (f : ℤ → M)
    (m : ℤ) (H : ℕ) :
    ∑ n ∈ s ∩ Ioc (m - H) m, f n = ∑ j ∈ range H, if m - j ∈ s then f (m - j) else 0 := by
  rw [inter_comm, ← sum_ite_mem (Ioc (m - H) m) s f, sum_Ioc_sub_eq_sum_range]

/-- If `m < n`, the summands `f m = β m`, `f n = γ n`, and `f k = γ k + β k` for
`m < k < n` regroup as the adjacent pairs `β k + γ (k + 1)` over `m ≤ k < n`. -/
theorem sum_Ico_eq_sum_Ico_add {M : Type*} [AddCommMonoid M] {f β γ : ℕ → M} {m n : ℕ}
    (hmn : m < n) (hfirst : f m = β m) (hmid : ∀ k ∈ Ico (m + 1) n, f k = γ k + β k)
    (hlast : f n = γ n) :
    ∑ k ∈ Ico m (n + 1), f k = ∑ k ∈ Ico m n, (β k + γ (k + 1)) := by
  -- peel off the endpoint summands
  have hf : ∑ k ∈ Ico m (n + 1), f k = f m + ∑ k ∈ Ico (m + 1) n, f k + f n := by
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_succ_top (by omega), add_assoc]
  -- peel off the first `β`-summand
  have hβ : ∑ k ∈ Ico m n, β k = β m + ∑ k ∈ Ico (m + 1) n, β k :=
    sum_eq_sum_Ico_succ_bot hmn β
  -- shift the `γ`-summands down by one and peel off the last one
  have hγ : ∑ k ∈ Ico m n, γ (k + 1) = ∑ k ∈ Ico (m + 1) n, γ k + γ n := by
    rw [sum_Ico_add' γ, sum_Ico_succ_top (by omega : m + 1 ≤ n)]
  simp only [hf, sum_congr rfl hmid, sum_add_distrib, hβ, hγ, hfirst, hlast]
  abel

/-- **Descending induction on tail sums.** A property `P j rⱼ` of the tail sums
`rⱼ = ∑_{j ≤ i < L} fᵢ` holds for every `j` if it holds from `L` on, where `rⱼ = 0`, and passes
from `j + 1` to `j` below `L`, where `rⱼ = fⱼ + rⱼ₊₁`. -/
theorem sum_Ico_decreasingInduction {M : Type*} [AddCommMonoid M] {f : ℕ → M} {L : ℕ}
    {P : ℕ → M → Prop} (hzero : ∀ j, L ≤ j → P j 0)
    (hstep : ∀ j < L, ∀ r, P (j + 1) r → P j (f j + r)) (j : ℕ) :
    P j (∑ i ∈ Ico j L, f i) := by
  rcases le_or_gt L j with hj | hj
  · rw [Ico_eq_empty_of_le hj, sum_empty]
    exact hzero j hj
  · refine Nat.decreasingInduction (motive := fun j _ ↦ P j (∑ i ∈ Ico j L, f i))
      (fun k hk ih ↦ ?_) ?_ hj.le
    · rw [sum_eq_sum_Ico_succ_bot hk]
      exact hstep k hk _ ih
    · rw [Ico_self, sum_empty]
      exact hzero L le_rfl

/-- A constant summed over the `n - 2` indices `1 ≤ k < n - 1` is `(n - 2)` times it. -/
theorem sum_Ico_one_sub_one_const {R : Type*} [NonAssocRing R] {n : ℕ} (hn : 2 ≤ n) (c : R) :
    ∑ _k ∈ Ico 1 (n - 1), c = ((n : R) - 2) * c := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub hn, Nat.cast_ofNat]

/-- Splitting an integer interval `[-a, b]` into its parts `0 ≤ j ≤ b` and `-a ≤ -j ≤ 0`, which
overlap in `0`. -/
theorem sum_Icc_eq_add_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a b : ℕ) :
    (∑ i ∈ Icc (-(a : ℤ)) b, F i) + F 0 =
      (∑ j ∈ range (b + 1), F j) + ∑ j ∈ range (a + 1), F (-(j : ℤ)) := by
  classical
  set s : Finset ℤ := (range (b + 1)).image (fun j : ℕ ↦ (j : ℤ)) with hs
  set t : Finset ℤ := (range (a + 1)).image (fun j : ℕ ↦ -(j : ℤ)) with ht
  have hunion : s ∪ t = Icc (-(a : ℤ)) b := by
    ext i
    simp only [hs, ht, mem_union, mem_image, mem_range, mem_Icc]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    · intro hi
      rcases le_or_gt 0 i with h | h
      · exact Or.inl ⟨i.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-i).toNat, by omega, by omega⟩
  have hinter : s ∩ t = {(0 : ℤ)} := by
    ext i
    simp only [hs, ht, mem_inter, mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨j, _, rfl⟩, k, _, hk'⟩
      omega
    · rintro rfl
      exact ⟨⟨0, by omega, by simp⟩, 0, by omega, by simp⟩
  have hkey := sum_union_inter (s₁ := s) (s₂ := t) (f := F)
  rw [hunion, hinter, sum_singleton] at hkey
  rw [hkey, hs, ht, sum_image (fun _ _ _ _ h ↦ by exact_mod_cast h),
    sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Reindexing a negative integer interval: the sum of F j over -a ≤ j < 0 is the sum
of F (-(k : ℤ) - 1) over k < a. -/
theorem sum_Ico_neg_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (a : ℕ) :
    ∑ j ∈ Ico (-(a : ℤ)) 0, F j = ∑ k ∈ range a, F (-(k : ℤ) - 1) := by
  rw [← sum_Ico_add_right_sub_eq (f := F) (-(a : ℤ)) 0 1, Ico_add_one_add_one_eq_Ioc]
  simpa only [zero_sub] using sum_Ioc_sub_eq_sum_range (fun x ↦ F (x - 1)) 0 a

/-- Reindexing a right-shifted integer interval: the product of `F j` over `c < j ≤ c + b` is the
product of `F (c + k + 1)` over `k < b`. -/
@[to_additive /-- Reindexing a right-shifted integer interval: the sum of `F j` over `c < j ≤ c + b`
is the sum of `F (c + k + 1)` over `k < b`. -/]
theorem prod_Ioc_add_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (c : ℤ) (b : ℕ) :
    ∏ j ∈ Ioc c (c + b), F j = ∏ k ∈ range b, F (c + k + 1) := by
  rw [Int.Ioc_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, prod_map]
  simp [add_right_comm c 1]

/-- Reindexing an integer interval starting at `0`: the product of `F j` over `0 < j ≤ b` is the
product of `F (k + 1)` over `k < b`. -/
@[to_additive /-- Reindexing an integer interval starting at `0`: the sum of `F j` over
`0 < j ≤ b` is the sum of `F (k + 1)` over `k < b`. -/]
theorem prod_Ioc_zero_eq_prod_range {M : Type*} [CommMonoid M] (F : ℤ → M) (b : ℕ) :
    ∏ j ∈ Ioc 0 (b : ℤ), F j = ∏ k ∈ range b, F ((k : ℤ) + 1) := by
  simpa only [zero_add] using prod_Ioc_add_eq_prod_range F 0 b

/-- Reindexing a centred integer interval: the sum of `F j` over `-n ≤ j ≤ n` is the sum of
`F (k - n)` over `k < 2 n + 1`. -/
theorem sum_Icc_neg_natCast_eq_sum_range {M : Type*} [AddCommMonoid M] (F : ℤ → M) (n : ℕ) :
    ∑ j ∈ Icc (-(n : ℤ)) n, F j = ∑ k ∈ range (2 * n + 1), F (k - n) := by
  refine sum_nbij' (fun j ↦ (j + n).toNat) (fun k ↦ (k : ℤ) - n) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    (fun j hj ↦ ?_) (fun k _ ↦ by simp) (fun j hj ↦ ?_)
  · simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · simp only [mem_Icc] at hj
    omega
  · simp only [mem_Icc] at hj
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]

/-- Reindex a sum over `Ico M (M + H)` by `range H`. -/
theorem sum_Ico_int_add_eq_sum_range {α : Type*} [AddCommMonoid α]
    (M : ℤ) (H : ℕ) (g : ℤ → α) :
    ∑ n ∈ Ico M (M + H), g n = ∑ j ∈ range H, g (M + (j : ℤ)) := by
  rw [Int.Ico_eq_finset_map, sum_map, add_sub_cancel_left, Int.toNat_natCast]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]

/-- Telescoping over an interval of integers:
`∏_{m ≤ k < n} f (k + 1) / f k = f n / f m` for `m ≤ n`. -/
@[to_additive /-- Telescoping over an interval of integers:
`∑_{m ≤ k < n} (f (k + 1) - f k) = f n - f m` for `m ≤ n`. -/]
theorem prod_Ico_int_div_of_le {α : Type*} [CommGroup α] (f : ℤ → α) {m n : ℤ} (h : m ≤ n) :
    ∏ k ∈ Ico m n, f (k + 1) / f k = f n / f m := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = m + t := ⟨(n - m).toNat, by omega⟩
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, Ico_add_one_right_eq_Icc, ← insert_right_Ico (by omega),
      prod_insert (by simp), ih, div_mul_div_cancel]

/-- Reindex a sum over the symmetric integer interval `[-K, K]` by `Fin (2 * K + 1)`. -/
theorem sum_Icc_neg_eq_sum_fin {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℤ → M) :
    ∑ n ∈ Icc (-(K : ℤ)) K, g n = ∑ k : Fin (2 * K + 1), g ((k : ℤ) - K) := by
  rw [sum_Icc_neg_natCast_eq_sum_range, ← Fin.sum_univ_eq_sum_range]

/-- Reindex a zero-padded sum over `Fin D` on the shifted window `[L, L + H)` by `range H`,
assuming `L + H ≤ D`. -/
theorem sum_fin_ite_sub_eq_sum_range {α : Type*} [AddCommMonoid α]
    {D L H : ℕ} (hD : L + H ≤ D) (g : ℕ → α) :
    (∑ k : Fin D, if L ≤ (k : ℕ) ∧ (k : ℕ) - L < H then g ((k : ℕ) - L) else 0) =
      ∑ j ∈ range H, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if L ≤ k ∧ k - L < H then g (k - L) else 0),
    ← sum_filter]
  have hfilt : (range D).filter (fun k ↦ L ≤ k ∧ k - L < H) = Ico L (L + H) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilt, sum_Ico_eq_sum_range, add_tsub_cancel_left]
  simp

/-- Gauss's sum cast into a not necessarily associative ring: twice the sum of the natural numbers
below `n` is `n (n - 1)`. -/
theorem sum_range_natCast_mul_two {R : Type*} [NonAssocRing R] (n : ℕ) :
    (∑ r ∈ range n, (r : R)) * 2 = n * (n - 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := congrArg (Nat.cast : ℕ → R) (sum_range_id_mul_two n)
  push_cast [Nat.cast_sub hn] at h
  exact h

/-- Six times the sum of the squares of the natural numbers below `n` is `n (n - 1) (2 n - 1)`. -/
theorem sum_range_id_sq_mul_six (n : ℕ) :
    (∑ i ∈ range n, i ^ 2) * 6 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, show 2 * (n + 1 + 1) - 1 = 2 * n + 3 by omega,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      ring

/-- The sum of the squares of the natural numbers below `n` is `n (n - 1) (2 n - 1) / 6`. -/
theorem sum_range_id_sq (n : ℕ) : ∑ i ∈ range n, i ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  rw [← sum_range_id_sq_mul_six, Nat.mul_div_cancel _ (by decide)]

/-- The quotients `i / H` for `i < H q + ρ` with `ρ ≤ H` sum to `H (q choose 2) + ρ q`. -/
private theorem sum_range_mul_add_div {H ρ : ℕ} (hρ : ρ ≤ H) (q : ℕ) :
    ∑ i ∈ range (H * q + ρ), i / H = H * q.choose 2 + ρ * q := by
  rcases H.eq_zero_or_pos with rfl | hH
  · simp [Nat.le_zero.mp hρ]
  -- A block `H q ≤ i < H q + ρ'` with `ρ' ≤ H` has constant quotient `q`.
  have hblock {ρ' : ℕ} (hρ' : ρ' ≤ H) (q : ℕ) : ∑ i ∈ range ρ', (H * q + i) / H = ρ' * q := by
    rw [sum_congr rfl fun i hi ↦ by
      rw [Nat.mul_add_div hH, Nat.div_eq_of_lt ((mem_range.mp hi).trans_le hρ'), add_zero],
      sum_const, card_range, smul_eq_mul]
  -- The complete blocks below `H q` contribute `H (q choose 2)`.
  have hfull (q : ℕ) : ∑ i ∈ range (H * q), i / H = H * q.choose 2 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, hblock le_rfl, Nat.choose_succ_succ,
        Nat.choose_one_right]
      ring
  rw [sum_range_add, hfull, hblock hρ]

/-- **Block sums of quotients.** Write `n = H q + ρ` with `q = n / H` and `ρ = n % H`. The
quotients `i / H` for `i < n` sum to `H (q choose 2) + ρ q`: the complete block
`H k ≤ i < H (k + 1)` contributes `H k` for each `k < q`, and the last block `H q ≤ i < n`
contributes `ρ q`. -/
theorem sum_range_div (n H : ℕ) :
    ∑ i ∈ range n, i / H = H * (n / H).choose 2 + n % H * (n / H) := by
  rcases H.eq_zero_or_pos with rfl | hH
  · simp
  conv_lhs => rw [← Nat.div_add_mod n H]
  exact sum_range_mul_add_div (Nat.mod_lt n hH).le _

/-- **The filling sum is at least quadratic.** For `0 < h`,
`L (L - h) ≤ 2 h ∑ i ∈ range L, i / h`; for `h = 1` this is `L (L - 1) ≤ 2 ∑ i ∈ range L, i`. -/
theorem mul_sub_le_two_mul_mul_sum_range_div {h : ℕ} (hh : 0 < h) (L : ℕ) :
    L * (L - h) ≤ 2 * h * ∑ i ∈ range L, i / h := by
  rcases le_or_gt L h with hL | hL
  · simp [Nat.sub_eq_zero_of_le hL]
  -- Write `L = h (q + 1) + ρ` with `ρ < h`; the sum is `h (q + 1 choose 2) + ρ (q + 1)` and
  -- `L - h = h q + ρ`, so the difference of the two sides is `ρ (h - ρ) ≥ 0`.
  rw [sum_range_div]
  obtain ⟨q, hq⟩ : ∃ q, L / h = q + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.le_div_iff_mul_le hh).2 (by omega))
  have hL' := Nat.div_add_mod L h
  have hρ : L % h < h := Nat.mod_lt L hh
  generalize L % h = ρ at hL' hρ ⊢
  rw [hq, mul_add_one] at hL'
  subst hL'
  have hc : (q + 1).choose 2 * 2 = (q + 1) * q := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _),
      Nat.add_sub_cancel]
  rw [hq, show h * q + h + ρ - h = h * q + ρ by omega]
  linarith [Nat.mul_le_mul_right ρ hρ.le, congrArg (· * (h * h)) hc]

/-- The sum of the squares of the natural numbers below `n`, cast into a ring, is
`n (n - 1) (2 n - 1)` after multiplying by `6`. -/
theorem sum_range_natCast_sq_mul_six {R : Type*} [Ring R] (n : ℕ) :
    (∑ r ∈ range n, (r : R) ^ 2) * 6 = n * (n - 1) * (2 * n - 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := congrArg (Nat.cast : ℕ → R) (sum_range_id_sq_mul_six n)
  push_cast [Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ 2 * n)] at h
  exact h

/-- The sum of the squares of `1, …, n`, cast into a semiring, is `n (n + 1) (2 n + 1)` after
multiplying by `6`. -/
theorem sum_range_natCast_add_one_sq_mul_six {R : Type*} [Semiring R] (n : ℕ) :
    (∑ j ∈ range n, ((j : R) + 1) ^ 2) * 6 = (n : R) * (n + 1) * (2 * n + 1) := by
  have h := sum_range_id_sq_mul_six (n + 1)
  rw [sum_range_succ', Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    mul_comm (n + 1) n] at h
  simpa using congrArg (Nat.cast : ℕ → R) h

/-- Twice the number of pairs `(j, i)` with `j < e` and `i + j ≤ r`, that is, the sum of `r + 1 - j`
over `j < e`, doubled. -/
theorem sum_range_sub_mul_two (r e : ℕ) (he : e ≤ r + 1) :
    (∑ j ∈ range e, ((r + 1 - j : ℕ) : ℤ)) * 2 = e * (2 * r + 3 - e) := by
  rw [sum_congr rfl fun j hj ↦ Nat.cast_sub (by grind), sum_sub_distrib, sub_mul,
    sum_range_natCast_mul_two]
  simp
  ring

/-- Gauss's sum read backwards: the sum of `n - j` over `j < n` is `1 + 2 + ⋯ + n`, which is
`n (n + 1) / 2`. -/
theorem sum_range_sub_id (n : ℕ) : ∑ j ∈ range n, (n - j) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih]
    grind

/-- The partial sums `∑_{1 ≤ k ≤ n} (-1) ^ (k + 1)` of the alternating sequence `1, -1, 1, …` are
`0` for even `n` and `1` for odd `n`; this is Mathlib's `neg_one_geom_sum` with the index shifted
by one. -/
theorem sum_Icc_neg_one_pow_add_one {R : Type*} [Ring R] (n : ℕ) :
    ∑ k ∈ Icc 1 n, (-1 : R) ^ (k + 1) = if Even n then 0 else 1 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right, ← neg_one_geom_sum]
  simp [pow_add]

/-- The signed partial sums `∑_{0 ≤ j < i} a j - ∑_{i ≤ j < 0} a j` of a sequence `a` indexed by
`ℤ` increase by `a i` from `i` to `i + 1`: they are the discrete primitive of `a` vanishing at
`0`. -/
theorem sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero {M : Type*} [AddCommGroup M] (a : ℤ → M)
    (i : ℤ) : ∑ j ∈ Ico 0 (i + 1), a j - ∑ j ∈ Ico (i + 1) 0, a j =
      ∑ j ∈ Ico 0 i, a j - ∑ j ∈ Ico i 0, a j + a i := by
  rcases le_or_gt 0 i with h | h
  · rw [Ico_eq_empty_of_le (by omega : (0 : ℤ) ≤ i + 1), Ico_eq_empty_of_le h,
      ← insert_Ico_right_eq_Ico_add_one h, sum_insert right_notMem_Ico]
    abel
  · rw [Ico_eq_empty_of_le (by omega : i + 1 ≤ 0), Ico_eq_empty_of_le h.le,
      ← insert_Ico_add_one_left_eq_Ico h, sum_insert (by simp)]
    abel

/-- Counted with sign, the integers between `0` and `k` sum to `k (k - 1) / 2`: twice
`∑_{0 ≤ j < k} j - ∑_{k ≤ j < 0} j` is `k (k - 1)`. For `k ≥ 0` only the first sum is nonempty
and this is Gauss's sum; for `k < 0` only the second one is. -/
theorem two_mul_sum_Ico_zero_sub_sum_Ico_zero (k : ℤ) :
    2 * (∑ j ∈ Ico 0 k, j - ∑ j ∈ Ico k 0, j) = k * (k - 1) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero (fun j => j)]
    linear_combination ih
  | pred i ih =>
    have := sum_Ico_zero_add_one_sub_sum_Ico_add_one_zero (fun j => j) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    linear_combination ih - 2 * this

/-- Gauss's sum over the integer interval `[0, k)` for `0 ≤ k`: `2 ∑_{0 ≤ j < k} j = k (k - 1)`,
the case of `Finset.two_mul_sum_Ico_zero_sub_sum_Ico_zero` whose reverse interval is empty. -/
theorem two_mul_sum_Ico_zero_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    2 * ∑ j ∈ Ico 0 k, j = k * (k - 1) := by
  have := two_mul_sum_Ico_zero_sub_sum_Ico_zero k
  rwa [Ico_eq_empty_of_le hk, sum_empty, sub_zero] at this

/-- The signed cardinality of the integer interval between `a` and `b` is `b - a`:
`#(Ico a b) - #(Ico b a) = b - a` for all `a b : ℤ`. -/
theorem card_Ico_sub_card_Ico (a b : ℤ) :
    ((Ico a b).card : ℤ) - (Ico b a).card = b - a := by
  simp only [Int.card_Ico]
  omega

/-- Counted with sign, the differences `k - j` for integers between `0` and `k` sum to
`k (k + 1) / 2`: twice `∑_{0 ≤ j < k} (k - j) - ∑_{k ≤ j < 0} (k - j)` is `k (k + 1)` for every
`k : ℤ`. -/
theorem two_mul_sum_Ico_zero_sub_sub_sum_Ico_zero_sub (k : ℤ) :
    2 * (∑ j ∈ Ico 0 k, (k - j) - ∑ j ∈ Ico k 0, (k - j)) = k * (k + 1) := by
  have hcard : ((Ico 0 k).card : ℤ) - (Ico k 0).card = k := by
    rw [card_Ico_sub_card_Ico, sub_zero]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination 2 * k * hcard - two_mul_sum_Ico_zero_sub_sum_Ico_zero k

/-- Counted with sign, the squares of the integers between `0` and `k` sum to
`k (k - 1) (2 k - 1) / 6`: six times `∑_{0 ≤ j < k} j ^ 2 - ∑_{k ≤ j < 0} j ^ 2` is
`k (k - 1) (2 k - 1)` for every `k : ℤ`. -/
theorem six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq (k : ℤ) :
    6 * (∑ j ∈ Ico 0 k, j ^ 2 - ∑ j ∈ Ico k 0, j ^ 2) = k * (k - 1) * (2 * k - 1) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Ico_eq_empty_of_le hk, sum_empty, sub_zero, Int.Ico_eq_finset_map, sum_map]
    simp [mul_comm (6 : ℤ), sum_range_natCast_sq_mul_six]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkn : k = -(n : ℤ) := by omega
    rw [hkn, Ico_eq_empty_of_le (by omega : -(n : ℤ) ≤ 0), sum_empty, zero_sub, mul_neg,
      Int.Ico_eq_finset_map, sum_map]
    simp only [sub_neg_eq_add, zero_add, Int.toNat_natCast, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply]
    have hsq_term (r : ℕ) : (-(n : ℤ) + (r : ℤ)) ^ 2 =
        (r : ℤ) ^ 2 - 2 * (n : ℤ) * (r : ℤ) + (n : ℤ) ^ 2 := by ring
    simp only [hsq_term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    have hsq := sum_range_natCast_sq_mul_six (R := ℤ) n
    have hlin := sum_range_natCast_mul_two (R := ℤ) n
    linear_combination -hsq + 6 * (n : ℤ) * hlin

/-- Counted with sign, the products `j (k - j)` for integers between `0` and `k` sum to
`(k ^ 3 - k) / 6`: six times `∑_{0 ≤ j < k} j * (k - j) - ∑_{k ≤ j < 0} j * (k - j)` is
`k ^ 3 - k` for every `k : ℤ`. -/
theorem six_mul_sum_Ico_zero_mul_sub_sub_sum_Ico_zero_mul_sub (k : ℤ) :
    6 * (∑ j ∈ Ico 0 k, j * (k - j) - ∑ j ∈ Ico k 0, j * (k - j)) = k ^ 3 - k := by
  simp only [mul_sub, ← sq, sum_sub_distrib, ← sum_mul]
  linear_combination
    3 * k * two_mul_sum_Ico_zero_sub_sum_Ico_zero k -
      six_mul_sum_Ico_zero_sq_sub_sum_Ico_zero_sq k

/-- A window sum `∑_{j - L ≤ k < j + L} f k` is the sum of `2 L` shifts of `f`: the `d`-th one
reads `f` at `j + d - L`, where this index is defined. -/
theorem sum_Ico_sub_add_eq_sum_range_indicator {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (L j : ℕ) :
    ∑ k ∈ Ico (j - L) (j + L), f k =
      ∑ d ∈ range (2 * L), {i | L ≤ i + d}.indicator (f ∘ fun i ↦ i + d - L) j := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.comp_apply]
  rw [← sum_filter]
  refine sum_nbij' (fun k ↦ k + L - j) (fun d ↦ j + d - L) (fun k hk ↦ ?_) (fun d hd ↦ ?_)
    (fun k hk ↦ ?_) (fun d hd ↦ ?_) fun k hk ↦ ?_
  all_goals simp only [mem_Ico, mem_filter, mem_range] at *
  all_goals first | omega | (congr 1; omega)

/-- Trapezoidal pairing on an integer interval `a ≤ n`: multiplying `g j * g (j + 1)` over
`j ∈ Ico a n` together with the two endpoint values `g a` and `g n` yields the square of
`∏ j ∈ Icc a n, g j`. -/
@[to_additive /-- Trapezoidal pairing on an integer interval `a ≤ n`: summing `g j + g (j + 1)`
over `j ∈ Ico a n` together with the two endpoint values `g a` and `g n` yields
`2 • ∑ j ∈ Icc a n, g j`. -/]
theorem prod_Ico_mul_mul_endpoints {M : Type*} [CommMonoid M] (g : ℤ → M) {a n : ℤ}
    (han : a ≤ n) :
    (∏ j ∈ Ico a n, (g j * g (j + 1))) * g a * g n = (∏ j ∈ Icc a n, g j) ^ 2 := by
  have hshift : ∏ j ∈ Ico a n, g (j + 1) = ∏ j ∈ Ioc a n, g j := by
    rw [prod_Ico_add' (f := g), Ico_add_one_add_one_eq_Ioc]
  calc (∏ j ∈ Ico a n, (g j * g (j + 1))) * g a * g n
      = ((∏ j ∈ Ico a n, g j) * g n) * (g a * ∏ j ∈ Ico a n, g (j + 1)) := by
          rw [prod_mul_distrib]; ac_rfl
    _ = (∏ j ∈ Icc a n, g j) * ∏ j ∈ Icc a n, g j := by
          rw [prod_Ico_mul_eq_prod_Icc han, hshift, mul_prod_Ioc_eq_prod_Icc han]
    _ = (∏ j ∈ Icc a n, g j) ^ 2 := (pow_two _).symm

/-- A sum over `Finset.Icc 0 N` of a sequence vanishing at `0` is its sum over
`Finset.Icc 1 N`. -/
theorem sum_Icc_zero_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] {f : ℕ → M} (h0 : f 0 = 0)
    (N : ℕ) : ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, h0, zero_add, ← Icc_add_one_left_eq_Ioc,
    zero_add]

/-- For naturals `N` and `K`, writing the weight `⌊K N / n⌋` as the number of `1 ≤ j < K` with
`n ≤ K N / j` and swapping the sums:
`∑_{N < n ≤ K N} ⌊K N / n⌋ f(n) = ∑_{1 ≤ j < K} ∑_{N < n ≤ K N / j} f(n)`. -/
theorem sum_Ioc_div_smul_eq_sum_Ico_sum_Ioc {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (N K : ℕ) :
    ∑ n ∈ Ioc N (K * N), (K * N / n) • f n = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N / j), f n := by
  have hcard : ∀ n ∈ Ioc N (K * N), K * N / n = #{j ∈ Ico 1 K | n ≤ K * N / j} := by
    intro n hn
    obtain ⟨hNn, hnKN⟩ := mem_Ioc.mp hn
    have hn0 : 0 < n := (Nat.zero_le N).trans_lt hNn
    have hK : 0 < K := Nat.pos_of_ne_zero fun hK ↦ by rw [hK, zero_mul] at hnKN; omega
    have hlt : K * N / n < K :=
      (Nat.div_lt_iff_lt_mul hn0).mpr ((Nat.mul_lt_mul_left hK).mpr hNn)
    have hfilter : {j ∈ Ico 1 K | n ≤ K * N / j} = Icc 1 (K * N / n) := by
      ext j
      simp only [mem_filter, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨⟨hj, -⟩, h⟩
        exact ⟨hj, (Nat.le_div_iff_mul_le hn0).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj).mp h)⟩
      · rintro ⟨hj, h⟩
        exact ⟨⟨hj, h.trans_lt hlt⟩, (Nat.le_div_iff_mul_le hj).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hn0).mp h)⟩
    rw [hfilter, Nat.card_Icc, add_tsub_cancel_right]
  calc ∑ n ∈ Ioc N (K * N), (K * N / n) • f n
      = ∑ n ∈ Ioc N (K * N), ∑ j ∈ Ico 1 K, if n ≤ K * N / j then f n else 0 :=
        sum_congr rfl fun n hn ↦ by rw [hcard n hn, ← sum_filter, sum_const]
    _ = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N), if n ≤ K * N / j then f n else 0 := sum_comm
    _ = ∑ j ∈ Ico 1 K, ∑ n ∈ Ioc N (K * N / j), f n := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← sum_filter]
        congr 1
        ext n
        simp only [mem_filter, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩, h.2⟩⟩

/-- For `0 < n ≤ H`, the distances `|n - n'|` with `0 < n' ≤ H` lie in `[0, H)` and each is taken
at most twice, so `∑_{0 < n' ≤ H} w(|n - n'|) ≤ 2 w(0) + 2 ∑_{1 ≤ k ≤ H} w(k)` for `w ≥ 0`. -/
theorem sum_Ioc_dist_le {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {w : ℕ → R}
    (hw : ∀ k, 0 ≤ w k) {n H : ℕ} (hn : n ∈ Ioc 0 H) :
    ∑ n' ∈ Ioc 0 H, w (Nat.dist n n') ≤ 2 * w 0 + 2 * ∑ k ∈ Icc 1 H, w k := by
  have hmaps : ∀ n' ∈ Ioc 0 H, Nat.dist n n' ∈ insert 0 (Icc 1 H) := by
    intro n' hn'
    simp only [mem_Ioc] at hn hn'
    simp only [mem_insert, mem_Icc, Nat.dist]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, ← mul_add, ← sum_insert (by simp), mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_congr rfl fun n' hn' ↦ by rw [(mem_filter.1 hn').2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw k)
  have hcard : {n' ∈ Ioc 0 H | Nat.dist n n' = k}.card ≤ ({n + k, n - k} : Finset ℕ).card :=
    card_le_card fun n' hn' ↦ by
      obtain ⟨-, hk⟩ := mem_filter.1 hn'
      unfold Nat.dist at hk
      simp only [mem_insert, mem_singleton]
      omega
  simpa using Nat.mono_cast (α := R) (hcard.trans card_le_two)

/-- For integers `a ≤ c ≤ b` and any `AddCommGroupWithOne R`, the threshold indicators
`if t ≤ c then (1 : R) else 0` over `t ∈ Finset.Ioc a b` sum to `(c : R) - a`. -/
theorem sum_Ioc_ite_le_eq_sub {R : Type*} [AddCommGroupWithOne R] {a b c : ℤ}
    (ha : a ≤ c) (hb : c ≤ b) :
    ∑ t ∈ Finset.Ioc a b, (if t ≤ c then (1 : R) else 0) = (c : R) - a := by
  rw [Finset.sum_boole, Finset.Ioc_filter_le_of_le_right hb, ← Int.cast_natCast,
    Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.2 ha), Int.cast_sub]

/-- Splitting off the bottom factor of a product over `Icc a (b + 1)` in `ℕ` and shifting the
rest: `∏_{a ≤ k ≤ b + 1} f k = f a * ∏_{a ≤ k ≤ b} f (k + 1)`. -/
@[to_additive /-- Splitting off the bottom term of a sum over `Icc a (b + 1)` in `ℕ` and shifting
the rest: `∑_{a ≤ k ≤ b + 1} f k = f a + ∑_{a ≤ k ≤ b} f (k + 1)`. -/]
theorem prod_Icc_succ_bot {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → M) :
    ∏ k ∈ Icc a (b + 1), f k = f a * ∏ k ∈ Icc a b, f (k + 1) := by
  rw [← Ico_add_one_right_eq_Icc, prod_eq_prod_Ico_succ_bot (by omega),
    ← Ico_add_one_right_eq_Icc, prod_Ico_add']

/-- For `a ≤ b ≤ c`, the product over `(a, b]` times the product over `(b, c]` is the product
over `(a, c]`. -/
@[to_additive /-- For `a ≤ b ≤ c`, the sum over `(a, b]` plus the sum over `(b, c]` is the sum
over `(a, c]`. -/]
theorem prod_Ioc_mul_prod_Ioc {α M : Type*} [LinearOrder α] [LocallyFiniteOrder α] [CommMonoid M]
    (f : α → M) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ k ∈ Ioc a b, f k) * ∏ k ∈ Ioc b c, f k = ∏ k ∈ Ioc a c, f k := by
  rw [← prod_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hab hbc]

/-- If `m < n` and `f i = 1` for `m < i < n`, the product of `f` over `(p, n)` is its product over
`(p, m]`. -/
@[to_additive /-- If `m < n` and `f i = 0` for `m < i < n`, the sum of `f` over `(p, n)` is its
sum over `(p, m]`. -/]
theorem prod_Ioo_eq_prod_Ioc_of_forall_eq_one {α M : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    [CommMonoid M] {f : α → M} {m n : α} (hmn : m < n) (hf : ∀ i, m < i → i < n → f i = 1) (p : α) :
    ∏ i ∈ Ioo p n, f i = ∏ i ∈ Ioc p m, f i := by
  refine (prod_subset (Ioc_subset_Ioo_right hmn) fun i hi hi' ↦ ?_).symm
  simp only [mem_Ioo, mem_Ioc, not_and, not_le] at hi hi'
  exact hf i (hi' hi.1) hi.2

/-- **Telescoping over an integer interval.** For `a ≤ b`, the backward differences
`x j - x (j - 1)` over `a < j ≤ b` add up to `x b - x a`. -/
theorem sum_Ioc_sub_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (x j - x (j - 1)) = x b - x a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hab, sum_insert (by simp), ih, add_sub_cancel_right,
      sub_add_sub_cancel]

/-- **Summation by parts** against the identity function of `ℤ`: for `a ≤ b`,
`∑_{a ≤ i < b} i • (f i - f (i + 1)) = a • f a + ∑_{a < i ≤ b} f i - b • f b`. -/
theorem sum_Ico_zsmul_sub_add_one {G : Type*} [AddCommGroup G] (f : ℤ → G) {a b : ℤ}
    (h : a ≤ b) :
    ∑ i ∈ Ico a b, i • (f i - f (i + 1)) = a • f a + ∑ i ∈ Ioc a b, f i - b • f b := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    rw [← insert_Ico_right_eq_Ico_add_one hb, sum_insert (by simp), ih,
      ← insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp), smul_sub, add_smul, one_smul]
    abel

/-- Summing the increments of `x` over `(k, n]` for as long as `P` has held at every index from
`k` on telescopes to `x m - x k`, where `m` is the first index from `k` on at which `P` fails, or
`n` if there is none. -/
theorem sum_Ioc_ite_forall_Ico_eq_sub {G : Type*} [AddCommGroup G] (x : ℤ → G) (P : ℤ → Prop)
    [DecidablePred P] {k m n : ℤ} (hm : m ∈ Icc k n) (hP : ∀ i ∈ Ico k m, P i)
    (hPm : m < n → ¬ P m) :
    ∑ j ∈ Ioc k n, (if ∀ i ∈ Ico k j, P i then x j - x (j - 1) else 0) = x m - x k := by
  rw [mem_Icc] at hm
  -- Split `(k, n]` at `m`: on `(k, m]` the predicate has held throughout, so the sum telescopes;
  -- on `(m, n]` it has failed at `m`, so every term vanishes.
  rw [← Ioc_union_Ioc_eq_Ioc hm.1 hm.2, sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    ← sum_Ioc_sub_sub_one x hm.1, ← add_zero (∑ j ∈ Ioc k m, (x j - x (j - 1)))]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ite_eq_left fun i hi ↦ hP i ?_
    simp only [mem_Ioc, mem_Ico] at hj hi ⊢
    omega
  · refine sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ ?_
    rw [mem_Ioc] at hj
    exact hPm (by omega) (h m (mem_Ico.2 ⟨hm.1, hj.1⟩))

/-- Summing the backward differences `x j - x (j - 1)` over `a < j ≤ b`, cut off after time `k`,
telescopes to `x m - x a`, where `m = max a (min k b)` is `k` clamped to `[a, b]` (and `m = a`
when the interval is empty). -/
theorem sum_Ioc_ite_le_sub_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) (a b k : ℤ) :
    ∑ j ∈ Ioc a b, (if j ≤ k then x j - x (j - 1) else 0) = x (max a (min k b)) - x a := by
  rw [← sum_filter]
  have hfilter : (Ioc a b).filter (· ≤ k) = Ioc a (max a (min k b)) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hfilter, sum_Ioc_sub_sub_one x (le_max_left _ _)]

/-- The product over `Icc (-(N + 1)) (N + 1)` is the product over `Icc (-N) N` times the two new
factors. This is `Finset.prod_Icc_succ_eq_mul_endpoints` for a commutative monoid. -/
@[to_additive /-- The sum over `Icc (-(N + 1)) (N + 1)` is the sum over `Icc (-N) N` plus the two
new terms. This is `Finset.sum_Icc_succ_eq_add_endpoints` for an additive commutative monoid. -/]
theorem prod_Icc_neg_natCast_succ {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (-(N : ℤ)) N, f n) * (f (-((N : ℤ) + 1)) * f ((N : ℤ) + 1)) := by
  rw [Icc_succ_succ, prod_union (by simp), prod_pair (by omega)]

/-- The product over `Icc (1 - (N + 1)) (N + 1)` is the product over `Icc (1 - N) N` times the two
new factors `f (-N)` and `f (N + 1)`. -/
@[to_additive /-- The sum over `Icc (1 - (N + 1)) (N + 1)` is the sum over `Icc (1 - N) N` plus
the two new terms `f (-N)` and `f (N + 1)`. -/]
theorem prod_Icc_one_sub_natCast_succ {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (1 - (N : ℤ)) N, f n) * (f (-(N : ℤ)) * f ((N : ℤ) + 1)) := by
  have h : Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1) =
      Icc (1 - (N : ℤ)) N ∪ {-(N : ℤ), (N : ℤ) + 1} := by
    ext n
    simp only [mem_Icc, mem_union, mem_insert, mem_singleton]
    omega
  rw [h, prod_union (by simp [disjoint_left]; omega), prod_pair (by omega)]

/-- The product over the symmetric interval `Icc (-N) N` is `f 0` times the product of the pairs
`f (-(k + 1)) * f (k + 1)` over `k < N`. -/
@[to_additive /-- The sum over the symmetric interval `Icc (-N) N` is `f 0` plus the sum of the
pairs `f (-(k + 1)) + f (k + 1)` over `k < N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n =
      f 0 * ∏ k ∈ range N, (f (-((k : ℤ) + 1)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, ih, prod_range_succ, mul_assoc]

/-- Let `D` be a function on the integers with `D (-n) ≤ D n` for `0 < n ≤ N`, and with strict
inequality for some natural number `n = j ≤ N`. Then the sum of `D n * n` over `Icc (-N) N` is
positive. -/
theorem sum_Icc_neg_natCast_mul_intCast_pos {R : Type*} [Ring R] [PartialOrder R]
    [IsStrictOrderedRing R] {D : ℤ → R} {N j : ℕ}
    (hD : ∀ n : ℕ, 0 < n → n ≤ N → D (-n) ≤ D n) (hjN : j ≤ N) (hlt : D (-j) < D j) :
    0 < ∑ n ∈ Icc (-(N : ℤ)) N, D n * n := by
  -- The terms of the sum at `n` and `-n` add up to `(D n - D (-n)) * n`.
  have hterm (k : ℕ) : D (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) : ℤ) + D ((k : ℤ) + 1) *
      ((k : ℤ) + 1 : ℤ) = (D (k + 1 : ℕ) - D (-(k + 1 : ℕ))) * (k + 1 : ℕ) := by
    push_cast
    rw [mul_neg, sub_mul, neg_add_eq_sub]
  rw [sum_Icc_neg_natCast_eq_add_sum_range, Int.cast_zero, mul_zero, zero_add]
  simp only [hterm]
  have hj : j ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
  exact sum_pos' (fun k hk ↦ mul_nonneg (sub_nonneg.mpr (hD _ k.succ_pos (mem_range.mp hk)))
    (Nat.cast_nonneg _)) ⟨i, mem_range.mpr hjN, mul_pos (sub_pos.mpr hlt)
      (Nat.cast_pos.mpr i.succ_pos)⟩

/-- The product over the interval `Icc (1 - N) N` is the product of the pairs `f (-k) * f (k + 1)`
over `k < N`. -/
@[to_additive /-- The sum over the interval `Icc (1 - N) N` is the sum of the pairs
`f (-k) + f (k + 1)` over `k < N`. -/]
theorem prod_Icc_one_sub_natCast_eq_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - (N : ℤ)) N, f n = ∏ k ∈ range N, (f (-(k : ℤ)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_one_sub_natCast_succ, ih, prod_range_succ]

/-- The product over `Icc (-N) N` is `f (-N)` times the product over `Icc (1 - N) N`. -/
@[to_additive /-- The sum over `Icc (-N) N` is `f (-N)` plus the sum over `Icc (1 - N) N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub {M : Type*} [CommMonoid M] (f : ℤ → M)
    (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n = f (-(N : ℤ)) * ∏ n ∈ Icc (1 - (N : ℤ)) N, f n := by
  have h : Icc (-(N : ℤ)) N = insert (-(N : ℤ)) (Icc (1 - (N : ℤ)) N) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, prod_insert (by simp only [mem_Icc]; omega)]

/-- Reflecting the upper tail `(i, n)` of `(0, n)` complements the reflected upper tail
`(n - 1 - i, n)`:
`∑ h ∈ Ioo i n, f (n - h) + ∑ h ∈ Ioo (n - 1 - i) n, f h = ∑ h ∈ Ioo 0 n, f h`. -/
theorem sum_Ioo_sub_add_sum_Ioo {M : Type*} [AddCommMonoid M] (f : ℕ → M) (i n : ℕ) :
    ∑ h ∈ Ioo i n, f (n - h) + ∑ h ∈ Ioo (n - 1 - i) n, f h = ∑ h ∈ Ioo 0 n, f h := by
  rcases lt_or_ge i n with hi | hi
  · rw [← Ico_add_one_left_eq_Ioo i, sum_Ico_reflect f (i + 1) (Nat.le_succ n),
      Nat.add_sub_cancel_left, Nat.add_sub_add_right, ← Ico_add_one_left_eq_Ioo (n - 1 - i),
      show n - 1 - i + 1 = n - i by omega, ← Ico_add_one_left_eq_Ioo 0, zero_add]
    exact sum_Ico_consecutive f (by omega) (Nat.sub_le n i)
  · rw [Ioo_eq_empty_of_le hi, sum_empty, zero_add, Nat.sub_eq_zero_of_le (by omega)]

end Finset

namespace Nat

/-- The first `z` odd numbers, written using natural subtraction, sum to `z ^ 2`. -/
theorem sum_Icc_one_two_mul_sub_one (z : ℕ) :
    ∑ j ∈ Finset.Icc 1 z, (2 * j - 1) = z ^ 2 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ = ∑ j ∈ Finset.range z, (0 + 2 * j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by omega
    _ = z ^ 2 := by simpa only [zero_add, pow_two] using Finset.sum_range_add_two_mul 0 z

/-- The dyadic block `[2^k, 2^{k+1})` has `2^k` elements. -/
theorem card_Ico_two_pow (k : ℕ) : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  omega

/-- The shifted dyadic block `[2^k - 1, 2^{k+1} - 1)` has `2^k` elements. -/
theorem card_Ico_two_pow_sub_one (k : ℕ) :
    (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  have := Nat.one_le_two_pow (n := k)
  omega

/-- The even numbers `2 k - 2` over `2 ≤ k ≤ m` sum to `m (m - 1)`. -/
theorem sum_Icc_two_two_mul_sub_two (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 m, (2 * k - 2) = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [← Finset.sum_range_id_mul_two, Finset.sum_range_succ', add_zero, Finset.sum_mul,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (by congr 1) fun i _ ↦ by omega

end Nat
