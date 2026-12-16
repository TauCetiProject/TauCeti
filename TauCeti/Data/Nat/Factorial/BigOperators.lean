/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Fin.StrictMono

/-!
# Factorials as products over a range

Product formulas for factorials:

* `Nat.cast_prod_range_add_mul_factorial`: in a commutative semiring,
  `(α + 1) ⋯ (α + n) · α! = (α + n)!`, the cast of `Nat.factorial_mul_ascFactorial`.
* `Nat.cast_centralBinom_eq_prod_range_add_mul_factorial_div`: in a field of characteristic zero,
  `(2α choose α) = (α + 1) ⋯ (α + n) · (2α)! / (α! (α + n)!)`.
* `Nat.prod_range_factorial_mul_prod_range_add_factorial`:
  `∏_{i < n} i! · ∏_{i < n} (i + n)! = ∏_{i < n} (2i)! (2i + 1)!`, both sides being
  `0! 1! ⋯ (2n - 1)!`.
* `Nat.four_pow_mul_prod_range_add_three_halves_mul_factorial`: in a field in which `2 ≠ 0`,
  `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!`, since `4 ^ n (3/2) ⋯ (n + 1/2)` is the
  product `2 ^ n · 3 · 5 ⋯ (2n + 1)` and `2 ^ n n!` is the product of the even numbers up to `2n`.
* `Nat.prod_Ico_natCast_sub`: `∏_{a < k ≤ n} (k - a) = (n - a)!` in a commutative ring.
* `Nat.prod_erase_abs_natCast_sub`: `∏_{k ≤ n, k ≠ j} |j - k| = j! (n - j)!` for `j ≤ n` in an
  ordered commutative ring.
* `Nat.prod_erase_abs_sub_natCast_le_factorial`: `∏_{k ≤ n, k ≠ j} |t - k| ≤ n!` for `t ∈ [0, n]`
  in an ordered commutative ring with a floor function; products of distances from a point of
  `[0, n]` to the integer nodes `0, …, n`, such as those in Lagrange basis polynomials of equally
  spaced points, are at most `n!`.
* `StrictMono.factorial_mul_factorial_le_prod_abs_sub`: `i! (n - i)! ≤ ∏_{j ≠ i} |vᵢ - vⱼ|` for
  integers `v₀ < ⋯ < vₙ`.
* `Nat.monotoneOn_factorial_div_two_pow`: `n! / 2 ^ n` increases with `n` for `n ≥ 1`.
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

/-- `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!` in a field in which `2 ≠ 0`. -/
theorem four_pow_mul_prod_range_add_three_halves_mul_factorial {K : Type*} [Field K]
    [NeZero (2 : K)] (n : ℕ) :
    (4 : K) ^ n * (∏ k ∈ range n, ((k : K) + 3 / 2)) * n.factorial = (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2 * (n + 1) + 1).factorial = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
      rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    rw [prod_range_succ, Nat.factorial_succ, h]
    push_cast
    linear_combination (4 * ((n : K) + 3 / 2) * (n + 1)) * ih +
      6 * ((n : K) + 1) * ((2 * n + 1).factorial : K) * h2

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

/-- `∏_{k ≤ n, k ≠ j} |j - k| = j! (n - j)!` for `j ≤ n`, in an ordered commutative ring. -/
theorem prod_erase_abs_natCast_sub [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n j : ℕ} (hj : j ≤ n) :
    ∏ k ∈ (range (n + 1)).erase j, |(j : R) - k| = j ! * (n - j)! := by
  have hsplit : (range (n + 1)).erase j = range j ∪ Ico (j + 1) (n + 1) := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (n + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [hsplit, prod_union hdisj, ← prod_range_self_natCast_sub (R := R) j,
    ← prod_Ico_natCast_sub (R := R) j n]
  congr 1
  · refine prod_congr rfl fun k hk => abs_of_pos ?_
    have : k < j := mem_range.mp hk
    rw [sub_pos]
    exact_mod_cast this
  · refine prod_congr rfl fun k hk => ?_
    have : j + 1 ≤ k := (mem_Ico.mp hk).1
    rw [abs_sub_comm, abs_of_pos]
    rw [sub_pos]
    exact_mod_cast this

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

/-- For a strictly increasing sequence `v₀ < ⋯ < vₙ` of integers, the product of the distances from
`vᵢ` to the other terms is at least `i! (n - i)!`, its value for `vⱼ = j`. -/
theorem _root_.StrictMono.factorial_mul_factorial_le_prod_abs_sub {n : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : StrictMono v) (i : Fin (n + 1)) :
    ((i : ℕ)! * (n - i)! : ℤ) ≤ ∏ j ∈ univ.erase i, |v i - v j| := by
  rw [← prod_erase_abs_natCast_sub (Nat.lt_succ_iff.mp i.isLt)]
  calc ∏ k ∈ (range (n + 1)).erase i, |((i : ℕ) : ℤ) - k|
      = ∏ j ∈ univ.erase i, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
        rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, ← Fin.valEmbedding_apply,
          ← map_erase, prod_map]
    _ ≤ ∏ j ∈ univ.erase i, |v i - v j| :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
          hv.abs_natCast_sub_natCast_le_abs_sub_int i j

/-- The quotients `n! / 2 ^ n` increase with `n` for `n ≥ 1`. -/
theorem monotoneOn_factorial_div_two_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] : MonotoneOn (fun n : ℕ ↦ (n ! : K) / 2 ^ n) (Set.Ici 1) := by
  refine monotoneOn_nat_Ici_of_le_succ fun n hn ↦ ?_
  rw [factorial_succ, cast_mul, _root_.pow_succ', mul_div_mul_comm]
  refine le_mul_of_one_le_left (div_nonneg n !.cast_nonneg (pow_nonneg zero_le_two n))
    ((one_le_div₀ two_pos).mpr ?_)
  exact_mod_cast succ_le_succ hn

end Nat
