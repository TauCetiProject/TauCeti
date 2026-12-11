/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Polynomial.EquispacedNode
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Lagrange basis of equally spaced points

Let `xⱼ = -1 + 2 j / n`, `0 ≤ j ≤ n`, be the `n + 1` equally spaced points of `[-1, 1]`
(`TauCeti.equispacedNode`) and `ℓⱼ` their Lagrange basis polynomials. The sum `∑ⱼ |ℓⱼ(x)|` is the
Lebesgue function of these points: it bounds the interpolant of a function by the function's
values at the nodes, and its supremum over `[-1, 1]` is the Lebesgue constant. This file shows that
it is at most `2 ^ n` on `[-1, 1]` and exceeds `2 ^ n / (4 n ^ 2)` at the midpoint `-1 + 1 / n` of
the first gap, so for `n ≥ 1` the Lebesgue constant of equally spaced points lies between these two
exponentially growing bounds.

The substitution `t = n (x + 1) / 2` takes the nodes to `0, 1, …, n` and leaves each `ℓⱼ`
unchanged, so `ℓⱼ(x) = ∏_{k ≠ j} (t - k) / (j - k)` and
`|ℓⱼ(x)| = C(n, j) / n! · ∏_{k ≠ j} |t - k|`. For `x ∈ [-1, 1]` the product is at most `n!`, giving
`|ℓⱼ(x)| ≤ C(n, j)`; summing, with `∑ⱼ C(n, j) = 2 ^ n`, bounds the Lebesgue function by `2 ^ n`. At
`t = 1 / 2` the product is at least `(n - 1)! / (2 (2 n - 1))`, which gives
`|ℓⱼ(-1 + 1 / n)| ≥ C(n, j) / (2 n (2 n - 1))` and the lower bound.

## Main results

* `TauCeti.eval_basis_equispacedNode`: `ℓⱼ(x) = ∏_{k ≠ j} (t - k) / (j - k)` with
  `t = n (x + 1) / 2`.
* `TauCeti.abs_eval_basis_equispacedNode`: `|ℓⱼ(x)| = C(n, j) / n! · ∏_{k ≠ j} |t - k|`.
* `TauCeti.abs_eval_basis_equispacedNode_le_choose`: `|ℓⱼ(x)| ≤ C(n, j)` on `[-1, 1]`.
* `TauCeti.sum_abs_eval_basis_equispacedNode_le`: `∑ⱼ |ℓⱼ(x)| ≤ 2 ^ n` on `[-1, 1]`.
* `TauCeti.choose_div_le_abs_eval_basis_equispacedNode`:
  `C(n, j) / (2 n (2 n - 1)) ≤ |ℓⱼ(-1 + 1 / n)|`.
* `TauCeti.two_pow_div_lt_sum_abs_eval_basis_equispacedNode`:
  `2 ^ n / (4 n ^ 2) < ∑ⱼ |ℓⱼ(-1 + 1 / n)|`.

## References

* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260, Theorem 2: the Lebesgue constant of
  `n + 1` equally spaced points exceeds `2 ^ (n - 2) / n ^ 2`.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

/-- `∏_{k < a} (a - k) = a!`. -/
private theorem prod_range_natCast_sub (a : ℕ) : ∏ k ∈ range a, ((a : ℝ) - k) = a ! := by
  rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact prod_congr rfl fun k hk => by rw [Nat.cast_sub (mem_range.mp hk).le]

/-- `∏_{a < k ≤ n} (k - a) = (n - a)!`. -/
private theorem prod_Ico_natCast_sub (a n : ℕ) :
    ∏ k ∈ Ico (a + 1) (n + 1), ((k : ℝ) - a) = (n - a)! := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_add_right, ← prod_range_add_one_eq_factorial,
    Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

/-- `∏_{k ≤ n, k ≠ j} |j - k| = j! (n - j)!`. -/
private theorem prod_erase_abs_natCast_sub {n j : ℕ} (hj : j ≤ n) :
    ∏ k ∈ (range (n + 1)).erase j, |(j : ℝ) - k| = j ! * (n - j)! := by
  have hsplit : (range (n + 1)).erase j = range j ∪ Ico (j + 1) (n + 1) := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) (n + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [hsplit, prod_union hdisj, ← prod_range_natCast_sub j, ← prod_Ico_natCast_sub j n]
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
private theorem prod_erase_abs_sub_natCast_le_of_mem_Icc {m n : ℕ} (hmn : m < n) (j : ℕ) {t : ℝ}
    (hmt : (m : ℝ) ≤ t) (htm : t ≤ m + 1) :
    ∏ k ∈ (range (n + 1)).erase j, |t - k| ≤ (m + 1)! * (n - m)! := by
  -- `|t - k|` is at most `b k`, which is `m + 1 - k` for `k ≤ m` and `k - m` for `k > m`; every
  -- `b k` is at least `1`, and `∏_{k ≤ n} b k = (m + 1)! (n - m)!`.
  set b : ℕ → ℝ := fun k => if k ≤ m then (m + 1 - k : ℝ) else (k - m : ℝ) with hb
  have hb₁ (k : ℕ) : 1 ≤ b k := by
    by_cases hk : k ≤ m
    · have : (k : ℝ) ≤ m := by exact_mod_cast hk
      simp only [hb, hk, ↓reduceIte]
      linarith
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hk)
      simp only [hb, hk, ↓reduceIte]
      linarith
  have hbt (k : ℕ) : |t - k| ≤ b k := by
    rw [abs_le]
    by_cases hk : k ≤ m
    · have : (k : ℝ) ≤ m := by exact_mod_cast hk
      simp only [hb, hk, ↓reduceIte]
      constructor <;> linarith
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hk)
      simp only [hb, hk, ↓reduceIte]
      constructor <;> linarith
  have hprod : ∏ k ∈ range (n + 1), b k = (m + 1)! * (n - m)! := by
    rw [← prod_range_mul_prod_Ico _ (by omega : m + 1 ≤ n + 1), ← prod_Ico_natCast_sub m n,
      ← prod_range_natCast_sub (m + 1)]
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

/-- For `t ∈ [0, n]` and any `j`, `∏_{k ≤ n, k ≠ j} |t - k| ≤ n!`. -/
private theorem prod_erase_abs_sub_natCast_le_factorial {n : ℕ} (j : ℕ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ n) : ∏ k ∈ (range (n + 1)).erase j, |t - k| ≤ n ! := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : t = 0 := le_antisymm (by simpa using ht₁) ht₀
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [erase_eq_of_notMem (by simpa using hj)]
      simp
  obtain ⟨m, hmn, hmt, htm⟩ : ∃ m : ℕ, m < n ∧ (m : ℝ) ≤ t ∧ t ≤ m + 1 := by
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

/-- `∏_{k ≤ m + 1} |1 / 2 - k| ≥ m! / 4`. -/
private theorem factorial_div_four_le_prod_abs_half_sub (m : ℕ) :
    (m ! : ℝ) / 4 ≤ ∏ k ∈ range (m + 2), |1 / 2 - (k : ℝ)| := by
  -- The factors are `1 / 2` for `k = 0, 1` and `k - 1 / 2 ≥ k - 1` for `k ≥ 2`.
  rw [prod_range_succ', prod_range_succ']
  have hle : (m ! : ℝ) ≤ ∏ i ∈ range m, |1 / 2 - ((i + 1 + 1 : ℕ) : ℝ)| := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [abs_sub_comm, abs_of_pos (by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])]
    push_cast
    linarith
  push_cast at hle
  norm_num
  linarith

/-- Lagrange basis polynomials of equally spaced points in the variable `t = n (x + 1) / 2`, which
takes the nodes `-1 + 2 k / n` to `k`: `ℓⱼ(x) = ∏_{k ≤ n, k ≠ j} (t - k) / (j - k)`. -/
theorem eval_basis_equispacedNode (n j : ℕ) (x : ℝ) :
    (Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval x =
      ∏ k ∈ (range (n + 1)).erase j, (n * (x + 1) / 2 - k) / (j - k) := by
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  refine prod_congr rfl fun k hk => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : k = 0 := by simpa using mem_of_mem_erase hk
    simp [equispacedNode_def]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hjk : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hk).symm)
  rw [equispacedNode_sub_equispacedNode, equispacedNode_def]
  field_simp
  ring

/-- The absolute value of a Lagrange basis polynomial of the `n + 1` equally spaced points
`-1 + 2 k / n`: with `t = n (x + 1) / 2`, `|ℓⱼ(x)| = C(n, j) / n! · ∏_{k ≤ n, k ≠ j} |t - k|`. -/
theorem abs_eval_basis_equispacedNode {n j : ℕ} (hj : j ≤ n) (x : ℝ) :
    |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval x| =
      n.choose j / n ! * ∏ k ∈ (range (n + 1)).erase j, |n * (x + 1) / 2 - k| := by
  rw [eval_basis_equispacedNode, abs_prod]
  simp_rw [abs_div]
  rw [prod_div_distrib, prod_erase_abs_natCast_sub hj,
    ← Nat.choose_mul_factorial_mul_factorial hj]
  have : (j ! : ℝ) * (n - j)! ≠ 0 := by positivity
  have : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  push_cast
  field_simp

/-- On `[-1, 1]` the Lagrange basis polynomial `ℓⱼ` of the `n + 1` equally spaced points is
bounded in absolute value by the binomial coefficient `C(n, j)`. -/
theorem abs_eval_basis_equispacedNode_le_choose {n j : ℕ} (hj : j ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval x| ≤ n.choose j := by
  rw [abs_eval_basis_equispacedNode hj]
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hprod := prod_erase_abs_sub_natCast_le_factorial (n := n) j (t := n * (x + 1) / 2)
    (div_nonneg (mul_nonneg hn' (by linarith [hx.1])) zero_le_two) (by nlinarith [hx.2])
  calc (n.choose j : ℝ) / n ! * ∏ k ∈ (range (n + 1)).erase j, |n * (x + 1) / 2 - k|
      ≤ n.choose j / n ! * n ! := by gcongr
    _ = n.choose j := by field_simp

/-- On `[-1, 1]` the Lebesgue function `∑ⱼ |ℓⱼ(x)|` of the `n + 1` equally spaced points is at
most `2 ^ n`. -/
theorem sum_abs_eval_basis_equispacedNode_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j ∈ range (n + 1), |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval x| ≤
      2 ^ n := by
  calc ∑ j ∈ range (n + 1), |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval x|
      ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) :=
        sum_le_sum fun j hj =>
          abs_eval_basis_equispacedNode_le_choose (Nat.lt_succ_iff.mp (mem_range.mp hj)) hx
    _ = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n

/-- At the midpoint `-1 + 1 / n` of the first gap between the `n + 1` equally spaced points, the
Lagrange basis polynomial `ℓⱼ` has absolute value at least `C(n, j) / (2 n (2 n - 1))`. For `n = 0`
the left side is `0`, since division by `0` gives `0`. -/
theorem choose_div_le_abs_eval_basis_equispacedNode (n j : ℕ) :
    n.choose j / (2 * n * (2 * n - 1)) ≤
      |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval (-1 + 1 / n : ℝ)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases lt_or_ge n j with hj | hj
  · simp [Nat.choose_eq_zero_of_lt hj]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [abs_eval_basis_equispacedNode hj,
    show (n : ℝ) * (-1 + 1 / n + 1) / 2 = 1 / 2 by field_simp; ring]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hall := factorial_div_four_le_prod_abs_half_sub m
  rw [← mul_prod_erase _ _ (mem_range.mpr (by omega : j < m + 2))] at hall
  have hj' : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
  have hJ : |1 / 2 - (j : ℝ)| ≤ m + 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  set P := ∏ k ∈ (range (m + 1 + 1)).erase j, |1 / 2 - (k : ℝ)|
  have hP : (m ! : ℝ) / (2 * (2 * m + 1)) ≤ P := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  calc ((m + 1).choose j : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1))
      = (m + 1).choose j / (m + 1)! * (m ! / (2 * (2 * m + 1))) := by
        rw [Nat.factorial_succ, show 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * m + 1 by push_cast; ring]
        push_cast
        field_simp
    _ ≤ (m + 1).choose j / (m + 1)! * P := by gcongr

/-- The Lebesgue function `∑ⱼ |ℓⱼ(x)|` of the `n + 1` equally spaced points exceeds
`2 ^ n / (4 n ^ 2)` at the midpoint `-1 + 1 / n` of the first gap, a point of `[-1, 1]` for
`n ≥ 1` (Trefethen–Weideman, Theorem 2). For `n = 0` the left side is `0`, since division by `0`
gives `0`. -/
theorem two_pow_div_lt_sum_abs_eval_basis_equispacedNode (n : ℕ) :
    2 ^ n / (4 * n ^ 2) <
      ∑ j ∈ range (n + 1),
        |(Lagrange.basis (range (n + 1)) (equispacedNode n) j).eval (-1 + 1 / n : ℝ)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Lagrange.basis]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc (2 : ℝ) ^ n / (4 * n ^ 2) < 2 ^ n / (2 * n * (2 * n - 1)) :=
        div_lt_div_of_pos_left (by positivity) (by nlinarith) (by nlinarith)
    _ = ∑ j ∈ range (n + 1), (n.choose j : ℝ) / (2 * n * (2 * n - 1)) := by
        rw [← sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := sum_le_sum fun j _ => choose_div_le_abs_eval_basis_equispacedNode n j

end TauCeti
