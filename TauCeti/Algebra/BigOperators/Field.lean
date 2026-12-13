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
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Finite products and sums in a field

## Factoring the leading power out of a product

For `q ≠ 0` in a field,
`∏ i ∈ s, (q ^ f i - 1) = q ^ (∑ i ∈ s, f i) * ∏ i ∈ s, (1 - (q ^ f i)⁻¹)`. This is how the orders
of the finite classical groups, which are products of factors `q ^ k - 1`, become the normalized
values `∏ (1 - q^{-k})` of local densities.

Likewise, for `w ≠ 0` a product of powers of `w - z` is `w` to the total exponent times the
product of the corresponding powers of `1 - z * w⁻¹`; in a normed field the latter product tends to
one as `w` tends to infinity (`Finset.tendsto_prod_one_sub_mul_inv_pow`).

## Main results

* `Multiset.prod_map_add_eq_pow_mul`: factoring `w ^ a.card` out of a multiset product of
  `x + w` for `w ≠ 0`.
* `Finset.sum_range_natCast`, `Finset.sum_range_natCast_sq`: sums of naturals and their squares in
  a division ring where `2 ≠ 0` (and, for the squares, also `3 ≠ 0`).
* `Finset.prod_pow_sub_one`: factoring `q ^ (∑ i ∈ s, f i)` out of `∏ i ∈ s, (q ^ f i - 1)`.
* `Finset.prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow`: factoring `w ^ (∑ z ∈ s, n z)`
  out of `∏ z ∈ s, (w - z) ^ n z`.
* `Finset.sum_range_add_mul_add_div_two`: the increments of a quadratic along a uniform grid sum to
  the increment of the quadratic from `0` to the end of the grid.
* `Finset.sum_sum_sum_erase_sub_inv_mul_sub_inv_eq_zero`: cyclic cancellation of off-diagonal
  products `(x i - x j)⁻¹ * (x i - x k)⁻¹` (`k ≠ j`) over an injective family on a finite set in any
  field.
* `Finset.sum_sum_Ioi_sub_div_sub`: the derivative of `∑_{i < j} log (x j - x i)` in a direction
  `d`, written as `∑_i d i ∑_{j ≠ i} 1 / (x i - x j)`.
* `Finset.sum_sum_erase_sub_inv_sq`: summing `(x i - x j)⁻¹ ^ 2` over ordered pairs of distinct
  indices counts every unordered pair twice.
* `Finset.sum_sq_div_sub_sq_sum_div`: the deficit in Bergström's inequality
  `(∑ a i) ^ 2 / ∑ b i ≤ ∑ a i ^ 2 / b i` is the weighted sum of squared residuals
  `∑ (a i - c * b i) ^ 2 / b i` with `c = (∑ a i) / ∑ b i`, an identity in any field with
  `b i ≠ 0`; in an ordered field with `b i > 0` this sum is nonnegative.
* `Finset.sum_Ico_inv_add_one_mul_add_two`: for `k ≤ N`, the telescoping sum
  `∑_{k ≤ n < N} ((n + 1)(n + 2))⁻¹ = (k + 1)⁻¹ - (N + 1)⁻¹` in a field of characteristic zero.
* `Finset.prod_Icc_one_sub_inv_sq`: the telescoping product
  `∏_{2 ≤ m ≤ n + 1} (1 - m⁻²) = (n + 2) / (2 (n + 1))` in a field of characteristic zero.
* `Finset.prod_Icc_one_add_div_intCast_add_mul`: in a field of characteristic zero, the product of
  `1 + ζ / (m + β)` over `-M ≤ m ≤ M` times the `M`-th partial Euler product
  `β ∏_{k < M} (1 - β ^ 2 / (k + 1) ^ 2)` for `β` is the one for `β + ζ`.
* `Finset.prod_Icc_ite_one_add_div_intCast`: in any field, the product of `1 + ζ / m` over the
  nonzero `m` with `-M ≤ m ≤ M` is `∏_{k < M} (1 - ζ ^ 2 / (k + 1) ^ 2)`.
-/

public section

namespace Multiset

/-- For `w ≠ 0`, `∏_{x ∈ a} (x + w) = w^|a| ∏_{x ∈ a} (x w⁻¹ + 1)`. -/
theorem prod_map_add_eq_pow_mul {K : Type*} [Field K] (a : Multiset K) {w : K} (hw : w ≠ 0) :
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

/-- **Factoring the leading power out of a product of powers of `w - z`.** For `w ≠ 0` in a field,
`∏ z ∈ s, (w - z) ^ n z = w ^ (∑ z ∈ s, n z) * ∏ z ∈ s, (1 - z * w⁻¹) ^ n z`. -/
theorem prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow {K : Type*} [Field K] (s : Finset K)
    (n : K → ℕ) {w : K} (hw : w ≠ 0) :
    ∏ z ∈ s, (w - z) ^ n z = w ^ (∑ z ∈ s, n z) * ∏ z ∈ s, (1 - z * w⁻¹) ^ n z := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun z _ ↦ ?_
  rw [← mul_pow]
  congr 1
  field_simp

/-- The expected increments `a * u + (k * a + a / 2) * a * X` of the quadratic
`t ↦ t * u + t ^ 2 * X / 2` along the grid `k * a` sum, over `k < n`, to the increment
`n * a * u + (n * a) ^ 2 * X / 2` of the quadratic from `0` to `n * a`. -/
theorem sum_range_add_mul_add_div_two {K : Type*} [Field K] [CharZero K] (a u X : K) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a * u + (k * a + a / 2) * a * X) =
      n * a * u + (n * a) ^ 2 * X / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The sum of the natural numbers below `n`, cast into a division ring where `2 ≠ 0`. -/
theorem sum_range_natCast {K : Type*} [DivisionRing K] [NeZero (2 : K)] (n : ℕ) :
    ∑ r ∈ range n, (r : K) = n * (n - 1) / 2 :=
  (eq_div_iff two_ne_zero).2 (sum_range_natCast_mul_two n)

/-- The sum of the squares of natural numbers below `n`, in a division ring where `2 ≠ 0` and
`3 ≠ 0`. -/
theorem sum_range_natCast_sq {K : Type*} [DivisionRing K] [NeZero (2 : K)] [NeZero (3 : K)]
    (n : ℕ) : ∑ r ∈ range n, (r : K) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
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

/-- **The gradient of a sum of logarithmic gaps.** Over a finite linearly ordered index type,
`∑_{i < j} (d j - d i) / (x j - x i) = ∑_i d i ∑_{j ≠ i} 1 / (x i - x j)`; this is the derivative
of `∑_{i < j} log (x j - x i)` in the direction `d`, in any division ring. No injectivity of `x`
is needed, since terms with `x i = x j` are `0` on both sides. -/
theorem sum_sum_Ioi_sub_div_sub {ι K : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] [DivisionRing K] (d x : ι → K) :
    ∑ i, ∑ j ∈ Ioi i, (d j - d i) / (x j - x i) =
      ∑ i, d i * ∑ j ∈ univ.erase i, 1 / (x i - x j) := by
  have hsplit (i j : ι) : (d j - d i) / (x j - x i) =
      d i / (x i - x j) + d j / (x j - x i) := by
    rw [← neg_sub (x i) (x j), div_neg, div_neg, sub_div, neg_sub, sub_eq_add_neg]
  -- Split `j ≠ i` into `i < j` and `j < i`, and exchange the sums in the second part.
  have herase (i : ι) : univ.erase i = Ioi i ∪ univ.filter (· < i) := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_filter, true_and]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hdisj (i : ι) : Disjoint (Ioi i) (univ.filter (· < i)) := by
    simp only [disjoint_left, mem_Ioi, mem_filter, mem_univ, true_and]
    exact fun j h h' ↦ lt_asymm h h'
  have hswap : ∑ i, ∑ j ∈ univ.filter (· < i), d i / (x i - x j) =
      ∑ i, ∑ j ∈ Ioi i, d j / (x j - x i) :=
    sum_comm' fun i j ↦ by simp only [mem_univ, mem_filter, mem_Ioi, true_and, and_true]
  simp_rw [hsplit, sum_add_distrib, mul_sum, mul_one_div, herase, sum_union (hdisj _),
    sum_add_distrib, hswap]

/-- **Symmetrizing the squared inverse gaps.** Summing `(x i - x j)⁻¹ ^ 2` over all ordered pairs
of distinct indices counts every unordered pair twice. -/
theorem sum_sum_erase_sub_inv_sq {ι K : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι] [Field K] (x : ι → K) :
    ∑ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ ^ 2 = 2 * ∑ i, ∑ j ∈ Ioi i, (x i - x j)⁻¹ ^ 2 :=
  calc ∑ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ ^ 2
      = ∑ i, ∑ j ∈ ({i}ᶜ : Finset ι), (x i - x j)⁻¹ ^ 2 := by
        simp_rw [compl_singleton]
    _ = ∑ i, ∑ j ∈ Ioi i, ((x i - x j)⁻¹ ^ 2 + (x j - x i)⁻¹ ^ 2) :=
        (sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i : ι ↦ (x i - x j)⁻¹ ^ 2)).symm
    _ = 2 * ∑ i, ∑ j ∈ Ioi i, (x i - x j)⁻¹ ^ 2 := by
        have hsym (i j : ι) : (x j - x i)⁻¹ ^ 2 = (x i - x j)⁻¹ ^ 2 := by
          rw [← neg_sub (x i) (x j), inv_neg, neg_sq]
        simp_rw [hsym, ← two_mul, ← mul_sum]

/-- The deficit in Bergström's inequality as a weighted sum of squared residuals: in a field, if
`b i ≠ 0` for `i ∈ s`, then
`∑ a i ^ 2 / b i - (∑ a i) ^ 2 / ∑ b i = ∑ (a i - c * b i) ^ 2 / b i`, where
`c = (∑ a i) / ∑ b i`. If `∑ b i = 0` then both sides equal `∑ a i ^ 2 / b i`. When the field is
ordered and every `b i` is positive, the right side is nonnegative, so this is the nonnegative
deficit of `Finset.sq_sum_div_le_sum_sq_div`. -/
theorem sum_sq_div_sub_sq_sum_div {ι K : Type*} [Field K] (s : Finset ι) {a b : ι → K}
    (hb : ∀ i ∈ s, b i ≠ 0) :
    ∑ i ∈ s, a i ^ 2 / b i - (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i =
      ∑ i ∈ s, (a i - (∑ j ∈ s, a j) / (∑ j ∈ s, b j) * b i) ^ 2 / b i := by
  set A := ∑ j ∈ s, a j
  set B := ∑ j ∈ s, b j
  -- Expand each square: `(a - c b) ^ 2 / b = a ^ 2 / b - 2 c a + c ^ 2 b`.
  have hterm : ∀ i ∈ s, (a i - A / B * b i) ^ 2 / b i =
      a i ^ 2 / b i - 2 * (A / B) * a i + (A / B) ^ 2 * b i := fun i hi ↦ by
    field_simp [hb i hi]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  obtain hB | hB := eq_or_ne B 0
  · simp [hB]
  · field_simp
    ring

/-- **A telescoping sum.** In a field of characteristic zero, for natural numbers `k ≤ N`,
`∑_{k ≤ n < N} ((n + 1)(n + 2))⁻¹ = (k + 1)⁻¹ - (N + 1)⁻¹`. -/
theorem sum_Ico_inv_add_one_mul_add_two {K : Type*} [Field K] [CharZero K] {k N : ℕ}
    (hkN : k ≤ N) :
    ∑ n ∈ Ico k N, (((n : K) + 1) * ((n : K) + 2))⁻¹ = ((k : K) + 1)⁻¹ - ((N : K) + 1)⁻¹ := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    have h1 : (N : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have h2 : (N : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    have h2' : (N : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    rw [sum_Ico_succ_top hkN, ih]
    push_cast
    field_simp
    ring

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
