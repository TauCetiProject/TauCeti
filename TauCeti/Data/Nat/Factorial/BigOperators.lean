/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Factorials as products over a range

Product formulas for factorials:

* `Nat.cast_prod_range_add_mul_factorial`: in a commutative semiring,
  `(α + 1) ⋯ (α + n) · α! = (α + n)!`, the cast of `Nat.factorial_mul_ascFactorial`.
* `Nat.prod_range_add_mul_add_one_modEq`: if `b * q ≡ a [MOD M]`, then
  `(a + b) (a + 2b) ⋯ (a + nb) ≡ b ^ n * n ! * (q + n).choose n [MOD M]`; and
  `Nat.prod_range_add_mul_add_one_eq_mod`: if moreover `(a + b n) ^ n < M`, the product is the
  remainder of the right side modulo `M`.
* `Nat.cast_centralBinom_eq_prod_range_add_mul_factorial_div`: in a field of characteristic zero,
  `(2α choose α) = (α + 1) ⋯ (α + n) · (2α)! / (α! (α + n)!)`.
* `Nat.prod_range_factorial_mul_prod_range_add_factorial`:
  `∏_{i < n} i! · ∏_{i < n} (i + n)! = ∏_{i < n} (2i)! (2i + 1)!`, both sides being
  `0! 1! ⋯ (2n - 1)!`.
* `Nat.cast_descFactorial_div_pow`: `q (q - 1) ⋯ (q - n + 1) / qⁿ = ∏_{i < n} (1 - i / q)` in a
  field in which `q ≠ 0`.
* `Nat.prod_Ico_natCast_sub`: `∏_{a < k ≤ n} (k - a) = (n - a)!` in a commutative ring.
* `Nat.prod_erase_natCast_sub`: the signed product of differences from an integer node.
* `Nat.prod_erase_add_one_div_sub`: the corresponding signed binomial weight.
* `Nat.prod_erase_abs_natCast_sub`: `∏_{k ≤ n, k ≠ j} |j - k| = j! (n - j)!` for `j ≤ n` in an
  ordered commutative ring.
* `Nat.prod_erase_abs_sub_natCast_le_factorial`: `∏_{k ≤ n, k ≠ j} |t - k| ≤ n!` for `t ∈ [0, n]`
  in an ordered commutative ring with a floor function; products of distances from a point of
  `[0, n]` to the integer nodes `0, …, n`, such as those in Lagrange basis polynomials of equally
  spaced points, are at most `n!`.
* `Nat.factorial_div_two_pow_le_factorial_div_two_pow`: `m!/2ᵐ ≤ k!/2ᵏ` for `1 ≤ m ≤ k` in an
  ordered field.
* `Nat.pow_self_le_factorial_sq`: `n ^ n ≤ (n!) ^ 2`, by pairing the factors `i + 1` and `n - i`.
* `Finset.factorial_card_le_prod_id`: a finite set of positive natural numbers has product at
  least the factorial of its cardinality, the product `1 · 2 ⋯ n` being the least.
* `Finset.factorial_card_le_prod_natAbs_sub`: integers all on one side of `i` have product of
  distances to `i` at least the factorial of their number.
* `Finset.factorial_mul_factorial_le_prod_natAbs_sub`: if `i` is a point of a set of `k + 1`
  integers with `r` of them below it, the product of its distances to the others is at least
  `r! (k - r)!`.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §4, for
  `Nat.prod_range_add_mul_add_one_modEq` and `Nat.prod_range_add_mul_add_one_eq_mod`.
-/

public section

open Finset
open scoped Nat

namespace Nat

/-- `(α + 1) ⋯ (α + n) · α! = (α + n)!` in a commutative semiring. -/
theorem cast_prod_range_add_mul_factorial {R : Type*} [CommSemiring R] (α n : ℕ) :
    (∏ m ∈ range n, ((α : R) + ((m : R) + 1))) * α.factorial = (α + n).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
  push_cast
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun m _ => by ring

/-- **Products of arithmetic progressions modulo `M`.** If `b * q ≡ a [MOD M]`, then
`∏_{k = 1}^{n} (a + b k) ≡ b ^ n * n ! * (q + n).choose n [MOD M]`: each factor is congruent to
`b (q + k)`, and `∏_{k = 1}^{n} (q + k) = n ! * (q + n).choose n`. -/
theorem prod_range_add_mul_add_one_modEq {a b q M : ℕ} (h : b * q ≡ a [MOD M]) (n : ℕ) :
    ∏ k ∈ range n, (a + b * (k + 1)) ≡ b ^ n * n ! * (q + n).choose n [MOD M] :=
  calc ∏ k ∈ range n, (a + b * (k + 1)) ≡ ∏ k ∈ range n, b * (q + 1 + k) [MOD M] :=
        ModEq.prod fun k _ => by
          rw [show b * (q + 1 + k) = b * q + b * (k + 1) by ring]
          exact h.symm.add_right _
    _ = b ^ n * n ! * (q + n).choose n := by
        rw [prod_mul_distrib, prod_const, card_range, ← ascFactorial_eq_prod_range,
          ascFactorial_eq_factorial_mul_choose, mul_assoc]

/-- **Products of arithmetic progressions as remainders.** If `(a + b n) ^ n < M` and
`b * q ≡ a [MOD M]`, then `∏_{k = 1}^{n} (a + b k)` is the remainder of
`b ^ n * n ! * (q + n).choose n` modulo `M`, the product being at most `(a + b n) ^ n`. -/
theorem prod_range_add_mul_add_one_eq_mod {a b q n M : ℕ} (hM : (a + b * n) ^ n < M)
    (h : b * q ≡ a [MOD M]) :
    ∏ k ∈ range n, (a + b * (k + 1)) = b ^ n * n ! * (q + n).choose n % M := by
  have hle : ∏ k ∈ range n, (a + b * (k + 1)) ≤ (a + b * n) ^ n := by
    simpa using prod_le_pow_card (range n) _ _ fun k hk =>
      Nat.add_le_add_left (Nat.mul_le_mul_left b (mem_range.1 hk)) a
  rw [← prod_range_add_mul_add_one_modEq h n, mod_eq_of_lt (hle.trans_lt hM)]

/-- `(2α choose α) = (α + 1) ⋯ (α + n) · (2α)! / (α! (α + n)!)` in a field of characteristic
zero. -/
theorem cast_centralBinom_eq_prod_range_add_mul_factorial_div {K : Type*} [Field K] [CharZero K]
    (α n : ℕ) :
    (α.centralBinom : K) = (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) *
      (((2 * α).factorial : K) / ((α.factorial : K) * (α + n).factorial)) := by
  have hfac (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hcb : (α.centralBinom : K) * α.factorial * α.factorial = (2 * α).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * α) (k := α) (by omega)
    rw [Nat.sub_eq_of_eq_add (two_mul α), ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  rw [mul_div_assoc', eq_div_iff (mul_ne_zero (hfac _) (hfac _))]
  linear_combination (-((α.centralBinom : K) * α.factorial)) *
      cast_prod_range_add_mul_factorial (R := K) α n +
    (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) * hcb

/-- `0! 1! ⋯ (n - 1)! · n! (n + 1)! ⋯ (2n - 1)! = 0! 1! ⋯ (2n - 1)!`, with the right side
grouped in pairs `(2i)! (2i + 1)!`. -/
theorem prod_range_factorial_mul_prod_range_add_factorial (n : ℕ) :
    (∏ i ∈ range n, i.factorial) * ∏ i ∈ range n, (i + n).factorial =
      ∏ i ∈ range n, (2 * i).factorial * (2 * i + 1).factorial := by
  have h : ∏ i ∈ range n, (i + n).factorial = ∏ i ∈ range n, (n + i).factorial :=
    prod_congr rfl fun i _ => by rw [Nat.add_comm]
  rw [h, ← prod_range_add, ← two_mul, prod_range_two_mul, prod_mul_distrib]

/-- The falling factorial `q (q - 1) ⋯ (q - n + 1)` divided by `qⁿ` is `∏_{i < n} (1 - i / q)`, in
a field in which `q ≠ 0`. Both sides vanish when `q < n`. -/
theorem cast_descFactorial_div_pow {K : Type*} [Field K] {q : ℕ} (hq : (q : K) ≠ 0) (n : ℕ) :
    (q.descFactorial n : K) / (q : K) ^ n = ∏ i ∈ range n, (1 - (i : K) / q) := by
  rw [descFactorial_eq_prod_range, ← Finset.prod_range_natCast_sub, eq_comm,
    prod_congr rfl fun i _ ↦ one_sub_div hq, prod_div_distrib, prod_const, card_range]

section IntegerNodes

variable {R : Type*}

/-- `∏_{k < a} (a - k) = a!`. -/
private theorem prod_range_self_natCast_sub [CommRing R] (a : ℕ) :
    ∏ k ∈ range a, ((a : R) - k) = a ! := by
  rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

/-- `∏_{a < k ≤ n} (k - a) = (n - a)!` in a commutative ring. -/
theorem prod_Ico_natCast_sub [CommRing R] (a n : ℕ) :
    ∏ k ∈ Ico (a + 1) (n + 1), ((k : R) - a) = (n - a)! := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_add_right, ← prod_range_add_one_eq_factorial,
    Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The product of the signed differences `k - j` over the integer nodes from `0` to `n`
other than `j`. Exactly `j` factors contribute a minus sign. -/
theorem prod_erase_natCast_sub [CommRing R] {n j : ℕ} (hj : j ≤ n) :
    ∏ k ∈ (range (n + 1)).erase j, ((k : R) - j) = (-1 : R) ^ j * j ! * (n - j)! := by
  have hsplit : (range (n + 1)).erase j = range j ∪ Ico (j + 1) (n + 1) := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (n + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [hsplit, prod_union hdisj, prod_Ico_natCast_sub, ← prod_range_self_natCast_sub (R := R) j]
  have hsign (k : ℕ) : (k : R) - j = -((j : R) - k) := (neg_sub _ _).symm
  simp_rw [hsign]
  rw [prod_neg, card_range]

/-- The product of the ratios `(k + 1) / (k - j)` on the other nodes is a signed binomial
coefficient. -/
theorem prod_erase_add_one_div_sub [Field R] [CharZero R] {n j : ℕ} (hj : j < n) :
    ∏ k ∈ (range n).erase j, ((k : R) + 1) / (k - (j : R)) =
      (-1 : R) ^ j * n.choose (j + 1) := by
  have hnum : ∏ k ∈ (range n).erase j, ((k : R) + 1) = (n ! : R) / (j + 1 : R) := by
    rw [eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j : (j : R) + 1 ≠ 0),
      prod_erase_mul _ (fun k : ℕ ↦ (k : R) + 1) (mem_range.mpr hj),
      ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    simp
  obtain _ | m := n
  · omega
  rw [prod_div_distrib, hnum, prod_erase_natCast_sub (Nat.le_of_lt_succ hj), cast_choose R hj,
    Nat.add_sub_add_right, factorial_succ j, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv _ ((-1 : R) ^ j * _ * _), mul_inv, mul_inv, ← inv_pow, inv_neg, inv_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `∏_{k ≤ n, k ≠ j} |j - k| = j! (n - j)!` for `j ≤ n`, in an ordered commutative ring. -/
theorem prod_erase_abs_natCast_sub [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n j : ℕ} (hj : j ≤ n) :
    ∏ k ∈ (range (n + 1)).erase j, |(j : R) - k| = j ! * (n - j)! := by
  simp_rw [abs_sub_comm (j : R)]
  rw [← abs_prod, prod_erase_natCast_sub hj, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]

/-- For `m < n`, `t ∈ [m, m + 1]` and any `j`, `∏_{k ≤ n, k ≠ j} |t - k| ≤ (m + 1)! (n - m)!`. -/
private theorem prod_erase_abs_sub_natCast_le_of_mem_Icc [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m n : ℕ} (hmn : m < n) (j : ℕ) {t : R}
    (hmt : (m : R) ≤ t) (htm : t ≤ m + 1) :
    ∏ k ∈ (range (n + 1)).erase j, |t - k| ≤ (m + 1)! * (n - m)! := by
  -- `|t - k|` is at most `b k`, which is `m + 1 - k` for `k ≤ m` and `k - m` for `k > m`; every
  -- `b k` is at least `1`, and `∏_{k ≤ n} b k = (m + 1)! (n - m)!`.
  set b : ℕ → R := fun k => if k ≤ m then (m + 1 - k : R) else (k - m : R) with hb
  have hb₁ (k : ℕ) : 1 ≤ b k := by
    by_cases hk : k ≤ m
    · have : (k : R) ≤ m := by exact_mod_cast hk
      simp only [hb, hk, ↓reduceIte]
      linarith
    · have : (m : R) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hk)
      simp only [hb, hk, ↓reduceIte]
      linarith
  have hbt (k : ℕ) : |t - k| ≤ b k := by
    rw [abs_le]
    by_cases hk : k ≤ m
    · have : (k : R) ≤ m := by exact_mod_cast hk
      simp only [hb, hk, ↓reduceIte]
      constructor <;> linarith
    · have : (m : R) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hk)
      simp only [hb, hk, ↓reduceIte]
      constructor <;> linarith
  have hprod : ∏ k ∈ range (n + 1), b k = (m + 1)! * (n - m)! := by
    rw [← prod_range_mul_prod_Ico _ (by omega : m + 1 ≤ n + 1), ← prod_Ico_natCast_sub (R := R) m n,
      ← prod_range_self_natCast_sub (R := R) (m + 1)]
    congr 1
    · refine prod_congr rfl fun k hk => ?_
      simp only [hb, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]
      push_cast
      ring
    · refine prod_congr rfl fun k hk => ?_
      have hk' : ¬k ≤ m := by
        have := (mem_Ico.mp hk).1
        omega
      simp only [hb, hk', ↓reduceIte]
  have hsub : ∏ k ∈ (range (n + 1)).erase j, b k ≤ ∏ k ∈ range (n + 1), b k := by
    by_cases hj : j ∈ range (n + 1)
    · rw [← mul_prod_erase _ _ hj]
      exact le_mul_of_one_le_left (prod_nonneg fun k _ => zero_le_one.trans (hb₁ k)) (hb₁ j)
    · rw [erase_eq_of_notMem hj]
  rw [← hprod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hbt k).trans hsub

/-- For `t ∈ [0, n]` and any `j`, `∏_{k ≤ n, k ≠ j} |t - k| ≤ n!`, in an ordered commutative ring
with a floor function. -/
theorem prod_erase_abs_sub_natCast_le_factorial [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {n : ℕ} (j : ℕ) {t : R}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ n) : ∏ k ∈ (range (n + 1)).erase j, |t - k| ≤ n ! := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : t = 0 := le_antisymm (by simpa using ht₁) ht₀
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [erase_eq_of_notMem (by simpa using hj)]
      simp
  obtain ⟨m, hmn, hmt, htm⟩ : ∃ m : ℕ, m < n ∧ (m : R) ≤ t ∧ t ≤ m + 1 := by
    rcases le_total ⌊t⌋₊ (n - 1) with h | h
    · exact ⟨⌊t⌋₊, by omega, Nat.floor_le ht₀, (Nat.lt_floor_add_one t).le⟩
    · refine ⟨n - 1, by omega, (Nat.cast_le.mpr h).trans (Nat.floor_le ht₀), ?_⟩
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
      push_cast
      linarith
  -- `(m + 1)! (n - m)! = (m + 1) n! / C(n, m) ≤ n!`, as `C(n, m) ≥ C(m + 1, m) = m + 1`.
  have hfac : (m + 1)! * (n - m)! ≤ n ! := by
    rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hmn.le, mul_assoc,
      mul_assoc]
    gcongr
    rw [← Nat.choose_succ_self_right m]
    exact Nat.choose_le_choose m hmn
  calc ∏ k ∈ (range (n + 1)).erase j, |t - k| ≤ (m + 1)! * (n - m)! :=
        prod_erase_abs_sub_natCast_le_of_mem_Icc hmn j hmt htm
    _ ≤ n ! := by exact_mod_cast hfac

end IntegerNodes

/-- `m!/2ᵐ ≤ k!/2ᵏ` for `1 ≤ m ≤ k` in an ordered field: passing from `m` to `k` multiplies the
factorial by `(m + 1) ⋯ k ≥ 2 ^ (k - m)`. -/
theorem factorial_div_two_pow_le_factorial_div_two_pow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    (m ! : K) / 2 ^ m ≤ k ! / 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
  have hfac : m ! * 2 ^ j ≤ (m + j)! :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      Nat.factorial_mul_pow_le_factorial
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, ← mul_assoc, mul_right_comm]
  gcongr
  exact_mod_cast hfac

/-- The square of `n!` is at least `n ^ n`: it is the product of the `n` numbers
`(i + 1) (n - i)`, `i < n`, and each of them is at least `n`. -/
theorem pow_self_le_factorial_sq (n : ℕ) : n ^ n ≤ n ! ^ 2 := by
  calc n ^ n = ∏ _i ∈ range n, n := by simp
    _ ≤ ∏ i ∈ range n, (i + 1) * (n - 1 - i + 1) := by
        refine prod_le_prod fun i hi ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
        rw [show i + k + 1 - 1 - i = k by lia, add_one_mul, mul_add_one]
        lia
    _ = n ! ^ 2 := by
        rw [prod_mul_distrib, prod_range_reflect (fun i ↦ i + 1), prod_range_add_one_eq_factorial,
          sq]

end Nat

namespace Finset

/-- The product of `n` distinct positive natural numbers is at least `n!`: the `m`-th smallest of
them is at least `m`. -/
theorem factorial_card_le_prod_id {s : Finset ℕ} (hs : 0 ∉ s) : (#s).factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hlt ih =>
    have hm : m ∉ t := fun h ↦ lt_irrefl m (hlt m h)
    -- `t` lies in `(0, m)`, so `m` exceeds the cardinality of `t`
    have hcard : #t + 1 ≤ m := by
      have := card_le_card fun x hx ↦ mem_Ioo.2
        ⟨Nat.pos_of_ne_zero fun h ↦ hs (h ▸ mem_insert_of_mem hx), hlt x hx⟩
      have hm0 : m ≠ 0 := fun h ↦ hs (h ▸ mem_insert_self m t)
      rw [Nat.card_Ioo] at this
      omega
    rw [card_insert_of_notMem hm, prod_insert hm, Nat.factorial_succ]
    exact Nat.mul_le_mul hcard (ih fun h ↦ hs (mem_insert_of_mem h))

/-- Distinct integers on one side of `i` have distinct positive distances to `i`, so their product
is at least the factorial of their number. -/
theorem factorial_card_le_prod_natAbs_sub {t : Finset ℤ} {i : ℤ}
    (ht : (∀ j ∈ t, j < i) ∨ ∀ j ∈ t, i < j) :
    (#t).factorial ≤ ∏ j ∈ t, (i - j).natAbs := by
  have hinj : Set.InjOn (fun j ↦ (i - j).natAbs) t := by
    intro a ha b hb hab
    simp only at hab
    rcases ht with h | h <;> have := h a ha <;> have := h b hb <;> omega
  have hprod := prod_image (f := fun x : ℕ ↦ x) hinj
  rw [← card_image_of_injOn hinj, ← hprod]
  refine factorial_card_le_prod_id fun h0 ↦ ?_
  obtain ⟨j, hj, hj0⟩ := mem_image.1 h0
  rcases ht with h | h <;> have := h j hj <;> omega

/-- If `i ∈ s` has `r` points of `s` below it and `k` other points in all, the product of its
distances to the other points is at least `r! (k - r)!`. -/
theorem factorial_mul_factorial_le_prod_natAbs_sub {s : Finset ℤ} {k : ℕ}
    (hs : #s = k + 1) {i : ℤ} (hi : i ∈ s) :
    (#(s.filter (· < i))).factorial * (k - #(s.filter (· < i))).factorial ≤
      ∏ j ∈ s.erase i, (i - j).natAbs := by
  classical
  rw [← prod_filter_mul_prod_filter_not (s.erase i) (· < i)]
  have hlow : (s.erase i).filter (· < i) = s.filter (· < i) := by
    ext j
    simp only [mem_filter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  have hhigh : #((s.erase i).filter (¬ · < i)) = k - #(s.filter (· < i)) := by
    have := card_filter_add_card_filter_not (s := s.erase i) (· < i)
    rw [card_erase_of_mem hi, hs, hlow] at this
    omega
  refine Nat.mul_le_mul ?_ ?_
  · rw [← hlow]
    exact factorial_card_le_prod_natAbs_sub (Or.inl fun j hj ↦ (mem_filter.1 hj).2)
  · rw [← hhigh]
    refine factorial_card_le_prod_natAbs_sub (Or.inr fun j hj ↦ ?_)
    obtain ⟨hj, hji⟩ := mem_filter.1 hj
    exact lt_of_le_of_ne (not_lt.1 hji) (mem_erase.1 hj).1.symm

end Finset
