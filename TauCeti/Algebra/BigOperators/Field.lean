/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Field.Basic

/-!
# Finite products and sums in a field

## Factoring the leading power out of a product

For `q ≠ 0` in a field,
`∏ i ∈ s, (q ^ f i - 1) = q ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (1 - (q ^ f i)⁻¹)`. This is how the orders
of the finite classical groups, which are products of factors `q ^ k - 1`, become the normalized
values `∏ (1 - q^{-k})` of local densities.

Likewise, for `w ≠ 0` a product of powers of `w - f i` is `w` to the total exponent times the
product of the corresponding powers of `1 - f i * w⁻¹`. For `s : Finset K` and `f = id` in a normed
field `K`, `Finset.tendsto_prod_one_sub_mul_inv_pow` shows that this second product tends to one
as `w` tends to infinity.

## Main results

* `Multiset.prod_map_add_eq_pow_mul`: factoring `w ^ a.card` out of a multiset product of
  `x + w` for `w ≠ 0` in a semifield.
* `Finset.sum_inv_card_eq_one`, `Fin.sum_inv_natCast_eq_one`: the constant weights `(#s)⁻¹` on a
  finite set `s`, and the constant weights `n⁻¹` on `Fin n`, sum to one in a division semiring where
  their denominator is nonzero.
* `Finset.sum_range_natCast_add_inv_two`: the first `n` unit interval midpoints sum to `n ^ 2 / 2`
  in a division semiring where `2 ≠ 0`.
* `Finset.sum_range_natCast`, `Finset.sum_range_natCast_sq`: sums of naturals and their squares in
  a division ring where `2 ≠ 0` (and, for the squares, also `3 ≠ 0`).
* `Finset.sum_range_mul_mod_add`: the sum of `a * (i % M) + b` over complete periods, in a division
  ring where `2 ≠ 0`.
* `Finset.prod_pow_sub_one`: factoring `q ^ (∑ i ∈ s, f i)` out of `∏ i ∈ s, (q ^ f i - 1)`.
* `Finset.prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow`: factoring `w ^ (∑ i ∈ s, n i)`
  out of `∏ i ∈ s, (w - f i) ^ n i`.
* `Finset.sum_range_add_mul_add_div_two`: the increments of a quadratic along a uniform grid sum to
  the increment of the quadratic from `0` to the end of the grid, in a division semiring where
  `2 ≠ 0`.
* `Finset.sum_sum_sum_erase_sub_inv_mul_sub_inv_eq_zero`: cyclic cancellation of off-diagonal
  products `(x i - x j)⁻¹ * (x i - x k)⁻¹` (`k ≠ j`) over an injective family on a finite set in any
  field.
* `Finset.sum_sum_Ioi_sub_div_sub`: the derivative of `∑_{i < j} log (x j - x i)` in a direction
  `d`, written as `∑_i d i ∑_{j ≠ i} 1 / (x i - x j)`.
* `Finset.sum_sum_erase_sub_inv_sq` counts each squared inverse gap twice in the sum over
  ordered pairs of distinct indices, even when some values coincide.
* `Finset.sum_sum_erase_div_sub_eq_zero`: the sum of `c i j / (x i - x j)` over the ordered pairs
  of distinct indices vanishes when `c` is symmetric.
* `Finset.sq_sum_div_sub`: the square of a sum of simple fractions `b j / (z - x j)` with distinct
  poles, written again in simple fractions.
* `Finset.sum_sq_div_sub_sq_sum_div`: the deficit in Bergström's inequality
  `(∑ a i) ^ 2 / ∑ b i ≤ ∑ a i ^ 2 / b i` is the weighted sum of squared residuals
  `∑ (a i - c * b i) ^ 2 / b i` with `c = (∑ a i) / ∑ b i`, an identity in any field whenever
  `b i = 0 → a i = 0`; in an ordered field with `b i ≥ 0` this sum is nonnegative.
* `Finset.sum_Ico_inv_add_one_mul_add_two`: for `k ≤ N`, the telescoping sum
  `∑_{k ≤ n < N} ((n + 1)(n + 2))⁻¹ = (k + 1)⁻¹ - (N + 1)⁻¹` in a division ring of characteristic
  zero.
* `Finset.prod_Icc_one_sub_inv_sq`: the telescoping product
  `∏_{2 ≤ m ≤ n + 1} (1 - m⁻²) = (n + 2) / (2 (n + 1))` in a field of characteristic zero.
* `Finset.prod_Ico_div_add_one`: for `a ≤ b` with `b ≠ 0`, the telescoping product
  `∏_{a ≤ j < b} j / (j + 1) = a / b` in a field of characteristic zero.
* `Finset.prod_Icc_one_add_div_intCast_add_mul`: in a field of characteristic zero, the product of
  `1 + ζ / (m + β)` over `-M ≤ m ≤ M` times the `M`-th partial Euler product
  `β ∏_{k < M} (1 - β ^ 2 / (k + 1) ^ 2)` for `β` is the one for `β + ζ`.
* `Finset.prod_Icc_ite_one_add_div_intCast`: in any field, the product of `1 + ζ / m` over the
  nonzero `m` with `-M ≤ m ≤ M` is `∏_{k < M} (1 - ζ ^ 2 / (k + 1) ^ 2)`.
-/

public section

namespace Multiset

/-- For `w ≠ 0` in a semifield, `∏_{x ∈ a} (x + w) = w^|a| ∏_{x ∈ a} (x w⁻¹ + 1)`. -/
theorem prod_map_add_eq_pow_mul {K : Type*} [Semifield K] (a : Multiset K) {w : K} (hw : w ≠ 0) :
    (a.map (· + w)).prod = w ^ a.card * (a.map fun x => x * w⁻¹ + 1).prod := by
  rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  field_simp

end Multiset

namespace Finset

/-- **Factoring the leading power out of a product of `q ^ k - 1`.** For `q ≠ 0` in a field,
`∏ i ∈ s, (q ^ f i - 1) = q ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (1 - (q ^ f i)⁻¹)`. -/
theorem prod_pow_sub_one {K ι : Type*} [Field K] {q : K} (hq : q ≠ 0) (s : Finset ι)
    (f : ι → ℕ) :
    ∏ i ∈ s, (q ^ f i - 1) = q ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (1 - (q ^ f i)⁻¹) := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hq)]

/-- **Factoring the leading power out of a product of powers of `w - f i`.** For `w ≠ 0` in a field,
`∏ i ∈ s, (w - f i) ^ n i = w ^ (∑ i ∈ s, n i) * ∏ i ∈ s, (1 - f i * w⁻¹) ^ n i`. -/
theorem prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow {ι K : Type*} [Field K] (s : Finset ι)
    (f : ι → K) (n : ι → ℕ) {w : K} (hw : w ≠ 0) :
    ∏ i ∈ s, (w - f i) ^ n i = w ^ (∑ i ∈ s, n i) * ∏ i ∈ s, (1 - f i * w⁻¹) ^ n i := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← mul_pow]
  congr 1
  field_simp

/-- **Uniform weights sum to one.** The constant weights `(#s)⁻¹` on a finite set `s` sum to one in
a division semiring where `#s ≠ 0`, for instance in `ℝ≥0` for nonempty `s`. Over a division ring
this is Mathlib's `Finset.sum_centroidWeights_eq_one_of_cast_card_ne_zero`. -/
theorem sum_inv_card_eq_one {ι K : Type*} [DivisionSemiring K] {s : Finset ι}
    (hs : (#s : K) ≠ 0) : ∑ _i ∈ s, (#s : K)⁻¹ = 1 := by
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs]

/-- The midpoints `k + 1/2` of the first `n` unit intervals sum to `n ^ 2 / 2`.
Doubling each midpoint gives the corresponding odd number `2 * k + 1`. -/
theorem sum_range_natCast_add_inv_two {K : Type*} [DivisionSemiring K] [NeZero (2 : K)]
    (n : ℕ) : ∑ k ∈ range n, ((k : K) + 2⁻¹) = (n : K) ^ 2 / 2 := by
  rw [eq_div_iff two_ne_zero, sum_mul]
  simp only [add_mul, inv_mul_cancel₀ (NeZero.ne (2 : K))]
  simpa [sq, two_mul, mul_two] using congrArg (Nat.cast : ℕ → K) (sum_range_add_two_mul 0 n)

/-- The increments `a * u + (k * a + a / 2) * a * X` of the quadratic
`t ↦ t * u + t ^ 2 * X / 2` along the grid `k * a` sum, over `k < n`, to the increment
`n * a * u + (n * a) ^ 2 * X / 2` of the quadratic from `0` to `n * a`, in any division semiring
where `2 ≠ 0`. -/
theorem sum_range_add_mul_add_div_two {K : Type*} [DivisionSemiring K] [NeZero (2 : K)]
    (a u X : K) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a * u + (k * a + a / 2) * a * X) =
      n * a * u + (n * a) ^ 2 * X / 2 := by
  have htwo (x : K) : Commute (2⁻¹ : K) x := (Nat.commute_cast x 2).symm.inv_left₀
  have hn : Commute (n : K) a := (Nat.commute_cast a n).symm
  have ha : a / 2 = 2⁻¹ * a := by rw [div_eq_mul_inv, (htwo a).eq]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  -- Factor out the common right multiplier before moving the central half past it.
  calc
    _ = (∑ k ∈ range n, ((k : K) + 2⁻¹)) * (a ^ 2 * X) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ha, ← add_mul]
      simp only [sq, mul_assoc]
    _ = (n : K) ^ 2 * (a ^ 2 * X) / 2 := by
      rw [sum_range_natCast_add_inv_two]
      simp only [div_eq_mul_inv]
      exact (htwo (a ^ 2 * X)).right_comm _
    _ = _ := by rw [hn.mul_pow, mul_assoc]

/-- The sum of the natural numbers below `n`, cast into a division ring where `2 ≠ 0`. -/
theorem sum_range_natCast {K : Type*} [DivisionRing K] [NeZero (2 : K)] (n : ℕ) :
    ∑ r ∈ range n, (r : K) = n * (n - 1) / 2 :=
  (eq_div_iff two_ne_zero).2 (sum_range_natCast_mul_two n)

/-- The sum of an affine function of the residues modulo `M` over `N` complete periods, in a
division ring where `2 ≠ 0`. -/
theorem sum_range_mul_mod_add {K : Type*} [DivisionRing K] [NeZero (2 : K)] (M N : ℕ) (a b : K) :
    ∑ i ∈ range (M * N), (a * (i % M : ℕ) + b) = N * (a * (M * (M - 1) / 2) + M * b) := by
  have hper : Function.Periodic (fun i : ℕ ↦ a * (i % M : ℕ) + b) M := fun i ↦ by simp
  have hsum := sum_range_mul_eq_nsmul_of_periodic hper 0 N
  simp only [zero_add] at hsum
  rw [hsum, sum_congr rfl fun k hk ↦ by rw [Nat.mod_eq_of_lt (mem_range.1 hk)], sum_add_distrib,
    ← mul_sum, sum_range_natCast, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]

/-- The sum of the squares of natural numbers below `n`, in a division ring where `2 ≠ 0` and
`3 ≠ 0`. -/
theorem sum_range_natCast_sq {K : Type*} [DivisionRing K] [NeZero (2 : K)] [NeZero (3 : K)]
    (n : ℕ) : ∑ r ∈ range n, (r : K) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  have h6 : (6 : K) ≠ 0 := by
    have h23 : (6 : K) = 2 * 3 := by norm_num
    rw [h23]
    exact mul_ne_zero two_ne_zero three_ne_zero
  exact (eq_div_iff h6).2 (sum_range_natCast_sq_mul_six n)

/-- **Cyclic partial-fraction cancellation over distinct points in a field.** For an injective
family `x` on a finite set `s`, all off-diagonal products `(x i - x j)⁻¹ * (x i - x k)⁻¹` (`k ≠ j`)
cancel in triples `(i, j, k)`, in every characteristic. -/
theorem sum_sum_sum_erase_sub_inv_mul_sub_inv_eq_zero {ι K : Type*} [DecidableEq ι] [Field K]
    (s : Finset ι) {x : ι → K} (hx : Set.InjOn x s) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s.erase j, (x i - x j)⁻¹ * (x i - x k)⁻¹) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hstep (f : ι → ι → K) : (∑ j ∈ insert a t, ∑ k ∈ (insert a t).erase j, f j k) =
        (∑ k ∈ t, f a k) + (∑ j ∈ t, f j a) + ∑ j ∈ t, ∑ k ∈ t.erase j, f j k := by
      rw [sum_insert hat, erase_insert hat, add_assoc]
      refine congrArg _ ((sum_congr rfl fun j hj ↦ ?_).trans sum_add_distrib)
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hat).symm,
        sum_insert fun ha ↦ hat (mem_of_mem_erase ha)]
    rw [sum_insert hat]
    simp_rw [hstep]
    simp only [sub_self, inv_zero, zero_mul, mul_zero, sum_const_zero, zero_add, sum_add_distrib]
    rw [ih (hx.mono (subset_insert a t)), add_zero]
    have h1 : (∑ j ∈ t, ∑ k ∈ t, (x j - x a)⁻¹ * (x j - x k)⁻¹) =
        ∑ j ∈ t, ∑ k ∈ t.erase j, (x j - x a)⁻¹ * (x j - x k)⁻¹ :=
      sum_congr rfl fun j hj ↦ by rw [← add_sum_erase t _ hj]; simp
    have h2 : (∑ i ∈ t, ∑ j ∈ t, (x i - x j)⁻¹ * (x i - x a)⁻¹) =
        ∑ j ∈ t, ∑ k ∈ t.erase j, (x k - x j)⁻¹ * (x k - x a)⁻¹ :=
      sum_comm.trans <| sum_congr rfl fun j hj ↦ by rw [← add_sum_erase t _ hj]; simp
    rw [h1, h2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun k hk ↦ ?_
    have hkt : k ∈ t := mem_of_mem_erase hk
    have hne {u v} (hu : u ∈ insert a t) (hv : v ∈ insert a t) (h : u ≠ v) : x u - x v ≠ 0 :=
      sub_ne_zero.2 (hx.ne hu hv h)
    have h_aj := hne (mem_insert_self a t) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hat).symm
    have h_ak := hne (mem_insert_self a t) (mem_insert_of_mem hkt)
      (ne_of_mem_of_not_mem hkt hat).symm
    have h_jk := hne (mem_insert_of_mem hj) (mem_insert_of_mem hkt) (ne_of_mem_erase hk).symm
    rw [← neg_sub (x a) (x j), ← neg_sub (x a) (x k), ← neg_sub (x j) (x k)]
    field_simp [h_aj, h_ak, h_jk]; ring

/-- The algebraic identity for the directional derivative of the sum of logarithmic gaps.
For real strictly increasing `x`, the left side differentiates `∑_{i < j} log (x j - x i)`
in direction `d`. The identity holds in any division ring, with zero gaps contributing zero. -/
theorem sum_sum_Ioi_sub_div_sub {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [DivisionRing K] (d x : ι → K) :
    ∑ i, ∑ j ∈ Ioi i, (d j - d i) / (x j - x i) =
      ∑ i, d i * ∑ j ∈ univ.erase i, 1 / (x i - x j) := by
  rw [TauCeti.sum_mul_sum_erase_eq_sum_sum_Ioi d (fun i j ↦ 1 / (x i - x j))]
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [mul_one_div, ← neg_sub (d j), ← neg_sub (x j), neg_div_neg_eq]
  · intro i j _
    rw [← neg_sub (x i), div_neg]

/-- Summing squared inverse gaps over ordered pairs counts each unordered pair twice.
In a division ring a zero gap contributes zero, so the values of `x` need not be distinct. -/
theorem sum_sum_erase_sub_inv_sq {ι K : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderTop ι] [DivisionRing K] (x : ι → K) :
    ∑ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ ^ 2 = 2 * ∑ i, ∑ j ∈ Ioi i, (x i - x j)⁻¹ ^ 2 := by
  let _ := LocallyFiniteOrderBot.ofIic ι (fun i ↦ univ.filter (· ≤ i)) fun _ _ ↦ by simp
  rw [sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi (fun i j ↦ (x i - x j)⁻¹ ^ 2),
    nsmul_eq_mul, Nat.cast_ofNat]
  intro i j
  rw [← neg_sub (x j), inv_neg, neg_sq]

/-- **Antisymmetric double sums vanish.** If `c i j = c j i` on `s`, the sum of
`c i j / (x i - x j)` over the ordered pairs of distinct indices of `s` is zero, in every
characteristic: the terms for `(i, j)` and `(j, i)` cancel. No injectivity of `x` is needed, since
a term with `x i = x j` is `c i j / 0 = 0`. -/
theorem sum_sum_erase_div_sub_eq_zero {ι K : Type*} [DecidableEq ι] [DivisionRing K] (s : Finset ι)
    (x : ι → K) {c : ι → ι → K} (hc : ∀ i ∈ s, ∀ j ∈ s, c i j = c j i) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, c i j / (x i - x j) = 0 := by
  -- The diagonal terms are `c i i / 0 = 0`, so the inner sums may run over all of `s`.
  rw [sum_congr rfl fun i _ ↦ sum_erase s (by rw [sub_self, div_zero]), ← sum_product']
  refine sum_involution (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p _ hne heq ↦ hne ?_)
    (fun p hp ↦ mem_product.2 ⟨(mem_product.1 hp).2, (mem_product.1 hp).1⟩)
    (fun p _ ↦ p.swap_swap)
  · obtain ⟨hi, hj⟩ := mem_product.1 hp
    rw [Prod.fst_swap, Prod.snd_swap, hc _ hj _ hi, ← neg_sub (x p.1), div_neg, add_neg_cancel]
  · have h : p.2 = p.1 := congrArg Prod.fst heq
    rw [h, sub_self, div_zero]

/-- **The square of a sum of simple fractions.** For an injective family `x` on `s` and `z` with
`z ≠ x j` for `j ∈ s`, `(∑ b j / (z - x j)) ^ 2` is the sum over `j ∈ s` of
`b j ^ 2 / (z - x j) ^ 2` and of `2 ∑_{k ≠ j} b j b k / (x j - x k)` divided by `z - x j`.

This generalizes the partial-fraction calculation in `fuchsianCoeffR_eq_normalForm` in
`DLMF/Heun/Fuchsian.lean` of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>). -/
theorem sq_sum_div_sub {ι K : Type*} [DecidableEq ι] [Field K] (s : Finset ι) {x : ι → K}
    (hx : Set.InjOn x s) (b : ι → K) {z : K} (hz : ∀ j ∈ s, z - x j ≠ 0) :
    (∑ j ∈ s, b j / (z - x j)) ^ 2 = ∑ j ∈ s, (b j ^ 2 / (z - x j) ^ 2 +
      2 * (∑ k ∈ s.erase j, b j * b k / (x j - x k)) / (z - x j)) := by
  -- For `j ≠ k`, `1 / ((z - x j) (z - x k))` splits into simple fractions at `x j` and `x k`.
  have key : ∀ j ∈ s, ∀ k ∈ s.erase j, b j / (z - x j) * (b k / (z - x k)) =
      b j * b k / (x j - x k) / (z - x j) + b k * b j / (x k - x j) / (z - x k) := by
    intro j hj k hk
    have hjk : x j - x k ≠ 0 :=
      sub_ne_zero.2 (hx.ne hj (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm)
    have hkj : x k - x j ≠ 0 := fun h ↦ hjk (by rw [← neg_sub, h, neg_zero])
    field_simp [hz j hj, hz k (mem_of_mem_erase hk)]
    ring
  have hswap : ∑ j ∈ s, ∑ k ∈ s.erase j, b k * b j / (x k - x j) / (z - x k) =
      ∑ j ∈ s, ∑ k ∈ s.erase j, b j * b k / (x j - x k) / (z - x j) :=
    sum_comm' fun j k ↦ by simp only [mem_erase]; tauto
  rw [sq, sum_mul_sum, sum_congr rfl fun j hj ↦ (add_sum_erase s _ hj).symm,
    sum_add_distrib, sum_congr rfl fun j hj ↦ sum_congr rfl (key j hj)]
  rw [sum_congr rfl fun j _ ↦ sum_add_distrib, sum_add_distrib, hswap, ← two_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← inv_pow]
  ring

/-- The deficit in Bergström's inequality as a weighted sum of squared residuals: in a field, if
`b i = 0 → a i = 0` for `i ∈ s`, then
`∑ a i ^ 2 / b i - (∑ a i) ^ 2 / ∑ b i = ∑ (a i - c * b i) ^ 2 / b i`, where
`c = (∑ a i) / ∑ b i`. If `∑ b i = 0` then both sides equal `∑ a i ^ 2 / b i`. When the field is
ordered and the weights are nonnegative, the right side is nonnegative. This extends
`Finset.sq_sum_div_le_sum_sq_div` from positive weights to weights that may vanish wherever
the corresponding numerator is zero. -/
theorem sum_sq_div_sub_sq_sum_div {ι K : Type*} [Field K] (s : Finset ι) {a b : ι → K}
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    ∑ i ∈ s, a i ^ 2 / b i - (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i =
      ∑ i ∈ s, (a i - (∑ j ∈ s, a j) / (∑ j ∈ s, b j) * b i) ^ 2 / b i := by
  set A := ∑ j ∈ s, a j
  set B := ∑ j ∈ s, b j
  -- Expand each square: `(a - c b) ^ 2 / b = a ^ 2 / b - 2 c a + c ^ 2 b`.
  have hterm : ∀ i ∈ s, (a i - A / B * b i) ^ 2 / b i =
      a i ^ 2 / b i - 2 * (A / B) * a i + (A / B) ^ 2 * b i := fun i hi ↦ by
    obtain hbi | hbi := eq_or_ne (b i) 0
    · simp [hbi, hab i hi hbi]
    · field_simp [hbi]
      ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  obtain hB | hB := eq_or_ne B 0
  · simp [hB]
  · field_simp
    ring

/-- **A telescoping sum.** In a division ring of characteristic zero, for natural numbers `k ≤ N`,
`∑_{k ≤ n < N} ((n + 1)(n + 2))⁻¹ = (k + 1)⁻¹ - (N + 1)⁻¹`. -/
theorem sum_Ico_inv_add_one_mul_add_two {K : Type*} [DivisionRing K] [CharZero K] {k N : ℕ}
    (hkN : k ≤ N) :
    ∑ n ∈ Ico k N, (((n : K) + 1) * ((n : K) + 2))⁻¹ = ((k : K) + 1)⁻¹ - ((N : K) + 1)⁻¹ := by
  have hstep (n : ℕ) : (((n : K) + 1) * ((n : K) + 2))⁻¹ =
      ((n : K) + 1)⁻¹ - (↑(n + 1) + 1 : K)⁻¹ := by
    simpa [add_assoc, one_add_one_eq_two] using
      TauCeti.inv_mul_add_one_eq_inv_sub_inv (K := K) (Nat.cast_add_one_ne_zero n)
        (by simpa using Nat.cast_add_one_ne_zero (R := K) (n + 1))
  rw [sum_congr rfl fun n _ ↦ hstep n]
  -- The reciprocal difference is the forward difference of the negative reciprocal.
  simpa only [neg_sub_neg] using sum_Ico_sub (fun n ↦ -((n : K) + 1)⁻¹) hkN

/-- **A telescoping product.** In a field of characteristic zero,
`∏_{2 ≤ m ≤ n + 1} (1 - m⁻²) = (n + 2) / (2 (n + 1))`, since `1 - m⁻² = (m - 1)(m + 1) / m ^ 2`. -/
theorem prod_Icc_one_sub_inv_sq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∏ m ∈ Icc 2 (n + 1), (1 - ((m : K) ^ 2)⁻¹) = (n + 2) / (2 * (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : (n : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    rw [prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

/-- **A telescoping product.** In a field of characteristic zero, for natural numbers `a ≤ b` with
`b ≠ 0`, `∏_{a ≤ j < b} j / (j + 1) = a / b`. -/
theorem prod_Ico_div_add_one {K : Type*} [Field K] [CharZero K] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≠ 0) : ∏ j ∈ Ico a b, (j : K) / (j + 1) = a / b := by
  have key : (∏ j ∈ Ico a b, (j : K) / (j + 1)) * b = a := by
    clear hb
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 : (b : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero b
      rw [prod_Ico_succ_top hab, ← ih]
      push_cast
      field_simp
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.2 hb) key

/-- The product of `1 + ζ / (m + β)` over `-M ≤ m ≤ M`, times the `M`-th partial Euler product
for `β`, is the `M`-th partial Euler product for `β + ζ`. -/
theorem prod_Icc_one_add_div_intCast_add_mul {K : Type*} [Field K] [CharZero K] {β : K}
    (hβ : ∀ m : ℤ, (m : K) + β ≠ 0) (ζ : K) (M : ℕ) :
    (∏ m ∈ Icc (-(M : ℤ)) M, (1 + ζ / (m + β))) *
        (β * ∏ k ∈ range M, (1 - β ^ 2 / ((k : K) + 1) ^ 2)) =
      (β + ζ) * ∏ k ∈ range M, (1 - (β + ζ) ^ 2 / ((k : K) + 1) ^ 2) := by
  induction M with
  | zero =>
    have h0 : β ≠ 0 := by simpa using hβ 0
    simp only [Nat.cast_zero, neg_zero, Icc_self, prod_singleton, Int.cast_zero, zero_add,
      range_zero, prod_empty, mul_one]
    field_simp
  | succ M ih =>
    have h1 : -((M : K) + 1) + β ≠ 0 := by simpa using hβ (-((M : ℤ) + 1))
    have h2 : (M : K) + 1 + β ≠ 0 := by simpa using hβ ((M : ℤ) + 1)
    have h3 : (M : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero M
    have hid : (1 + ζ / (-((M : K) + 1) + β)) * (1 + ζ / ((M : K) + 1 + β)) *
        (1 - β ^ 2 / ((M : K) + 1) ^ 2) = 1 - (β + ζ) ^ 2 / ((M : K) + 1) ^ 2 := by
      field_simp
      ring
    rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, prod_range_succ, prod_range_succ]
    push_cast
    linear_combination ((1 + ζ / (-((M : K) + 1) + β)) * (1 + ζ / ((M : K) + 1 + β)) *
        (1 - β ^ 2 / ((M : K) + 1) ^ 2)) * ih +
      ((β + ζ) * ∏ k ∈ range M, (1 - (β + ζ) ^ 2 / ((k : K) + 1) ^ 2)) * hid

/-- The product of `1 + ζ / m` over the nonzero `m` with `-M ≤ m ≤ M` is the product of
`1 - ζ ^ 2 / (k + 1) ^ 2` over `k < M`. -/
theorem prod_Icc_ite_one_add_div_intCast {K : Type*} [Field K] (ζ : K) (M : ℕ) :
    ∏ m ∈ Icc (-(M : ℤ)) M, (if m = 0 then 1 else 1 + ζ / (m : K)) =
      ∏ k ∈ range M, (1 - ζ ^ 2 / ((k : K) + 1) ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM1 : (M : ℤ) + 1 ≠ 0 := by omega
    have hM2 : -((M : ℤ) + 1) ≠ 0 := by omega
    have key (a : K) : (1 + ζ / -a) * (1 + ζ / a) = 1 - ζ ^ 2 / a ^ 2 := by
      rw [div_neg, ← div_pow]
      ring
    rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, prod_range_succ, ih, ite_eq_right hM1,
      ite_eq_right hM2]
    push_cast
    rw [key]

end Finset

namespace Fin

/-- The constant weights `n⁻¹` on `Fin n` sum to one in a division semiring where `n ≠ 0`. -/
theorem sum_inv_natCast_eq_one {K : Type*} [DivisionSemiring K] (n : ℕ) [NeZero (n : K)] :
    ∑ _i : Fin n, (n : K)⁻¹ = 1 := by
  have hn : ((Finset.univ : Finset (Fin n)).card : K) ≠ 0 := by
    rw [Finset.card_fin]
    exact NeZero.ne _
  simpa only [Finset.card_fin] using Finset.sum_inv_card_eq_one hn

end Fin
