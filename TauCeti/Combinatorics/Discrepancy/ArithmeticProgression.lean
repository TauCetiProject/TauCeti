/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Sqrt
import TauCeti.Analysis.Polynomial.CircleAverageCoeff
import TauCeti.Analysis.SpecialFunctions.Trigonometric.JordanCosineSum

/-!
# The arithmetic progressions in an interval

For a natural number `n`, the family `TauCeti.arithProg n` of arithmetic progressions in
`{0, ..., n - 1}` is indexed by triples `(a, d, ℓ)` with `a < n`, `d < n` and `ℓ ≤ n`: the set of
the triple is the set of points `x < n` of the form `a + k * d` with `k < ℓ`. With `d = 0` the set
of a triple is a single point or empty. For `n = 0` the index type is empty.

Roth's theorem gives a lower bound of order `n ^ (1 / 4)` for the discrepancy of this family; this
file proves it with the constant `1 / 8`. Fix a
colouring `χ`, let `F = ∑ x < n, χ x X ^ x`, and for `L = ⌊√n⌋ / 2 + 1` and `1 ≤ d ≤ 4 L - 1` let
`G_d = ∑ k < L, X ^ (k d)`. The coefficient of `X ^ m` in `F * G_d` is the imbalance of `χ` on a
set of the family. Parseval's identity on the unit circle and Dirichlet's approximation theorem
give `L ^ 2 n / 4 ≤ ∑_d ∑_m (coefficient of X ^ m in F * G_d) ^ 2`, and the number of nonzero
terms is at most `2 n (4 L - 1)`, so some set has imbalance at least `n ^ (1 / 4) / 8`.

## Main definitions

* `TauCeti.arithProg n`: the family of arithmetic progressions in `{0, ..., n - 1}`.

## Main statements

* `TauCeti.mem_arithProg`: membership in a set of the family.
* `TauCeti.arithProg_singleton`, `TauCeti.arithProg_length_zero`: a triple of length `1` gives a
  single point, and a triple of length `0` gives the empty set.
* `TauCeti.sum_arithProg_eq_sum_range`: for a positive difference, the sum over the progression
  of `(a, d, ℓ)` is a sum over `k < ℓ`.
* `TauCeti.one_le_setSystemDisc_arithProg`: for `0 < n` the discrepancy of the family is at
  least `1`.
* `TauCeti.rpow_div_eight_le_setSystemDisc_arithProg`: Roth's lower bound
  `n ^ (1 / 4) / 8 ≤ setSystemDisc (arithProg n)`.

## References

* J. Fox, M. W. Xu and Y. Zhou, *Discrepancy in modular arithmetic progressions*,
  arXiv:2104.03929v1 (2021), §1, p. 1 (statement of Roth's bound).
* L. Li and A. Nikolov, *Discrepancy of arithmetic progressions in boxes and convex bodies*,
  arXiv:2504.12598v2 (2026), §1, p. 2 (statement of Roth's bound).
* K. F. Roth, *Remark concerning integer sequences*, Acta Arith. 9 (1964), 257-260; attributed,
  not consulted.
-/

public section

namespace TauCeti

open Finset

/-- The arithmetic progressions in `{0, ..., n - 1}`: for a start `a < n`, a difference `d < n`
and a length `ℓ ≤ n`, the set of the points `x < n` of the form `a + k * d` with `k < ℓ`. -/
def arithProg (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1

/-- Unfolding the arithmetic progression of an index triple. -/
theorem arithProg_def (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) :
    arithProg n p = univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1 :=
  (rfl)

/-- A point `x` lies in the arithmetic progression of the triple `p = (a, d, ℓ)` exactly when
`x = a + k * d` for some `k < ℓ`. -/
@[simp]
theorem mem_arithProg {n : ℕ} {p : Fin n × Fin n × Fin (n + 1)} {x : Fin n} :
    x ∈ arithProg n p ↔ ∃ k < (p.2.2 : ℕ), (x : ℕ) = p.1 + k * p.2.1 := by
  simp [arithProg_def]

/-- The arithmetic progression of length `1` with start `a` is the single point `a`. -/
@[simp]
theorem arithProg_singleton {n : ℕ} (a d : Fin n) : arithProg n (a, d, 1) = {a} := by
  have h1 : 1 < n + 1 := Nat.succ_lt_succ a.pos
  ext x
  simp [Fin.ext_iff, Nat.mod_eq_of_lt h1]

/-- The arithmetic progression of length `0` is empty. -/
@[simp]
theorem arithProg_length_zero {n : ℕ} (a d : Fin n) : arithProg n (a, d, 0) = ∅ := by
  ext x
  simp

/-- For `0 < n`, the discrepancy of the arithmetic progressions in `{0, ..., n - 1}` is at least
`1`: every colouring has imbalance `1` on a single point. -/
theorem one_le_setSystemDisc_arithProg {n : ℕ} (hn : 0 < n) :
    1 ≤ setSystemDisc (arithProg n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (le_setSystemDisc_iff _).2 fun x ↦ ⟨(⟨0, hn⟩, ⟨0, hn⟩, 1), ?_⟩
  rw [arithProg_singleton, sum_singleton, abs_unit_intCast]

open Polynomial

variable {M : Type*} [AddCommMonoid M]

private theorem extend_val_of_le {n : ℕ} (f : Fin n → M) {y : ℕ} (h : n ≤ y) :
    Function.extend Fin.val f 0 y = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ by have := a.isLt; rw [ha] at this; omega

/-- For a positive difference, the sum of `f` over the progression of `(a, d, ℓ)` is the sum of
the extension of `f` by `0` to `ℕ` over the points `a + k * d` with `k < ℓ`. -/
theorem sum_arithProg_eq_sum_range {n : ℕ} (f : Fin n → M)
    (p : Fin n × Fin n × Fin (n + 1)) (hd : 0 < (p.2.1 : ℕ)) :
    ∑ v ∈ arithProg n p, f v =
      ∑ k ∈ range p.2.2, Function.extend Fin.val f 0 (p.1 + k * p.2.1) := by
  rw [← sum_filter_add_sum_filter_not (range p.2.2) (fun k ↦ (p.1 : ℕ) + k * p.2.1 < n),
    sum_eq_zero (s := (range p.2.2).filter fun k ↦ ¬(p.1 : ℕ) + k * p.2.1 < n)
      (fun k hk ↦ extend_val_of_le f (not_lt.1 (mem_filter.1 hk).2)), add_zero]
  symm
  refine sum_bij (fun k hk ↦ ⟨p.1 + k * p.2.1, (mem_filter.1 hk).2⟩) (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun k hk ↦
      Fin.val_injective.extend_apply f 0 ⟨_, (mem_filter.1 hk).2⟩)
  · exact mem_arithProg.2 ⟨k, mem_range.1 (mem_filter.1 hk).1, rfl⟩
  · exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel (Fin.ext_iff.1 h))
  · obtain ⟨k, hk, hx⟩ := mem_arithProg.1 hx
    exact ⟨k, mem_filter.2 ⟨mem_range.2 hk, by rw [← hx]; exact x.isLt⟩, Fin.ext hx.symm⟩

/-- The sum `∑ k < L, f (m - k * d)` of the extension of `f` by `0`, over the terms with
`k * d ≤ m`, is the sum of `f` over a set of `arithProg n`. -/
private theorem exists_sum_arithProg_eq {n : ℕ} (f : Fin n → M) (L : Fin (n + 1)) (d : Fin n)
    (hd : 0 < (d : ℕ)) (m : ℕ) :
    ∃ p, ∑ v ∈ arithProg n p, f v = ∑ k ∈ range L,
      if k * (d : ℕ) ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0 := by
  obtain ⟨L, hLn⟩ := L
  obtain ⟨d, hdn⟩ := d
  dsimp only at hd ⊢
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨(⟨0, by omega⟩, ⟨d, hdn⟩, 0), by simp⟩
  obtain ⟨q, hq⟩ : ∃ q, q = m / d := ⟨_, rfl⟩
  have hqm : q * d ≤ m := by rw [hq]; exact Nat.div_mul_le_self m d
  have hmq : m < d * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ m hd
  set k₁ := min (L - 1) q with hk₁
  have hk₁d : k₁ * d ≤ m := (Nat.mul_le_mul_right d (min_le_right _ _)).trans hqm
  have hle : ∀ k ≤ k₁, k * d ≤ k₁ * d := fun k hk ↦ Nat.mul_le_mul_right d hk
  have hzero : ∀ k ∈ Ico (k₁ + 1) L, ¬k * d ≤ m := fun k hk h ↦ by
    have hk := mem_Ico.1 hk
    have hqk := Nat.mul_le_mul_right d (show q + 1 ≤ k by omega)
    rw [Nat.mul_comm] at hmq
    exact lt_irrefl m (hmq.trans_le (hqk.trans h))
  have hsplit : (∑ k ∈ range L, if k * d ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0) =
      ∑ k ∈ range (k₁ + 1), Function.extend Fin.val f 0 (m - k * d) := by
    rw [← sum_range_add_sum_Ico _ (show k₁ + 1 ≤ L by omega),
      sum_eq_zero (s := Ico (k₁ + 1) L) fun k hk ↦ by simp [hzero k hk], add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm := (hle k (by have := mem_range.1 hk; omega)).trans hk₁d
    simp [hkm]
  rw [hsplit]
  by_cases ha : m - k₁ * d < n
  · refine ⟨(⟨m - k₁ * d, ha⟩, ⟨d, hdn⟩, ⟨k₁ + 1, by omega⟩), ?_⟩
    rw [sum_arithProg_eq_sum_range f _ hd,
      ← sum_range_reflect (fun k ↦ Function.extend Fin.val f 0 (m - k * d))]
    refine sum_congr rfl fun j hj ↦ congrArg (Function.extend Fin.val f 0) ?_
    dsimp only
    have hj := mem_range.1 hj
    have hjd := hle j (by omega)
    rw [show k₁ + 1 - 1 - j = k₁ - j by omega, Nat.sub_mul]
    omega
  · refine ⟨(⟨0, by omega⟩, ⟨d, hdn⟩, 0), ?_⟩
    rw [arithProg_length_zero, sum_empty]
    exact (sum_eq_zero fun k hk ↦ extend_val_of_le f
      (by have := hle k (by have := mem_range.1 hk; omega); omega)).symm

/-- The number of pairs `(d, m)` with `1 ≤ d ≤ 4 L - 1` and `m < n + (L - 1) d` is at most
`2 n (4 L - 1)` when `2 L (L - 1) ≤ n`. -/
private theorem sum_range_add_mul_succ_le {n L : ℕ} (h : 2 * L * (L - 1) ≤ n) :
    ∑ i ∈ range (4 * L - 1), (n + (L - 1) * (i + 1)) ≤ 2 * n * (4 * L - 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  rw [show 4 * (K + 1) - 1 = 4 * K + 3 by omega, Nat.add_sub_cancel] at *
  have g : (∑ i ∈ range (4 * K + 3), (i + 1)) * 2 = (4 * K + 4) * (4 * K + 3) := by
    have := sum_range_id_mul_two (4 * K + 3 + 1)
    rw [sum_range_succ'] at this
    simpa using this
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  nlinarith

/-- For every `L`, `L ^ 2 / 4` times the average of `‖p.eval z‖ ^ 2` over the unit circle is at
most the sum over `1 ≤ d ≤ 4 L - 1` of the averages of `‖(p * ∑ k < L, X ^ (k * d)).eval z‖ ^ 2`.
At every point of the circle one of the factors `∑ k < L, z ^ (k * d)` has norm at least
`L / 2`. -/
private theorem sq_div_four_mul_circleAverage_le_sum_circleAverage (p : ℂ[X]) (L : ℕ) :
    (L : ℝ) ^ 2 / 4 * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
      ∑ i ∈ range (4 * L - 1), Real.circleAverage
        (fun z ↦ ‖(p * ∑ k ∈ range L, X ^ (k * (i + 1))).eval z‖ ^ 2) 0 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  set G : ℕ → ℂ[X] := fun d ↦ ∑ k ∈ range L, X ^ (k * d) with hG
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 1 :=
    fun g hg ↦ hg.continuousOn.circleIntegrable'
  rw [← Real.circleAverage_fun_sum (f := fun i z ↦ ‖(p * G (i + 1)).eval z‖ ^ 2)
    fun i _ ↦ hint _ ((p * G (i + 1)).continuous.norm.pow 2), ← smul_eq_mul,
    ← Real.circleAverage_fun_smul]
  refine Real.circleAverage_mono (hint _ (by have := p.continuous; fun_prop))
    (hint _ (continuous_finsetSum _ fun i _ ↦ ((p * G (i + 1)).continuous.norm.pow 2)))
    fun z hz ↦ ?_
  have hz' : ‖z‖ = 1 := by simpa using hz
  obtain ⟨d, hd0, hd4, hdz⟩ := Complex.exists_div_two_le_norm_sum_range_pow_mul hz' hL
  have hGd : (L : ℝ) ^ 2 / 4 ≤ ‖(G d).eval z‖ ^ 2 := by
    simp only [hG, eval_finsetSum, eval_pow, eval_X]
    calc (L : ℝ) ^ 2 / 4 = (L / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hdz 2
  calc ((L : ℝ) ^ 2 / 4) • ‖p.eval z‖ ^ 2 ≤ ‖(p * G (d - 1 + 1)).eval z‖ ^ 2 := by
        rw [Nat.sub_add_cancel hd0, eval_mul, norm_mul, mul_pow, smul_eq_mul, mul_comm]
        gcongr
    _ ≤ _ := single_le_sum (f := fun i ↦ ‖(p * G (i + 1)).eval z‖ ^ 2)
        (fun i _ ↦ by positivity) (mem_range.2 (by omega))

/-- The Fourier step of Roth's theorem: if `|f| = 1` on `{0, ..., n - 1}`, every set of
`arithProg n` has imbalance at most `c`, and `4 L ≤ n`, then
`L ^ 2 / 4 * n ≤ c ^ 2 * ∑_{1 ≤ d ≤ 4 L - 1} (n + (L - 1) d)`. -/
private theorem sq_div_four_mul_le {n L : ℕ} (f : Fin n → ℝ) (hf : ∀ v, |f v| = 1) {c : ℝ}
    (hc : ∀ p, |∑ v ∈ arithProg n p, f v| ≤ c) (h4L : 4 * L ≤ n) :
    (L : ℝ) ^ 2 / 4 * n ≤
      c ^ 2 * ∑ i ∈ range (4 * L - 1), ((n + (L - 1) * (i + 1) : ℕ) : ℝ) := by
  set F : ℂ[X] := ∑ y ∈ range n, C ((Function.extend Fin.val f 0 y : ℝ) : ℂ) * X ^ y with hF
  set G : ℕ → ℂ[X] := fun d ↦ ∑ k ∈ range L, X ^ (k * d) with hG
  have hFc : ∀ y, F.coeff y = Function.extend Fin.val f 0 y := by
    intro y
    rw [hF, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [extend_val_of_le f (not_lt.1 (mem_range.not.1 h)), Complex.ofReal_zero]
  have hPc : ∀ d m, (F * G d).coeff m =
      ((∑ k ∈ range L,
        if k * d ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0 : ℝ) : ℂ) := by
    intro d m
    simp only [hG, mul_sum, finsetSum_coeff, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul_X_pow', hFc]
    split_ifs <;> simp
  have hvanish : ∀ d m, n + (L - 1) * d ≤ m → (F * G d).coeff m = 0 := by
    intro d m hm
    rw [hPc, sum_eq_zero fun k hk ↦ ?_, Complex.ofReal_zero]
    split_ifs with hkm
    · have : k * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by have := mem_range.1 hk; omega)
      exact extend_val_of_le f (by omega)
    · rfl
  have hupper : ∀ i ∈ range (4 * L - 1), Real.circleAverage
      (fun z ↦ ‖(F * G (i + 1)).eval z‖ ^ 2) 0 1 ≤ c ^ 2 * ((n + (L - 1) * (i + 1) : ℕ) : ℝ) := by
    intro i hi
    have hi := mem_range.1 hi
    rw [← sum_range_sq_norm_coeff_eq_circleAverage _ (hvanish (i + 1))]
    calc _ ≤ ∑ m ∈ range (n + (L - 1) * (i + 1)), c ^ 2 := sum_le_sum fun m _ ↦ by
          obtain ⟨p, hp⟩ := exists_sum_arithProg_eq f ⟨L, by omega⟩ ⟨i + 1, by omega⟩
            i.succ_pos m
          rw [hPc, Complex.norm_real, Real.norm_eq_abs, ← hp]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc p) 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hF2 : Real.circleAverage (fun z ↦ ‖F.eval z‖ ^ 2) 0 1 = n := by
    rw [← sum_range_sq_norm_coeff_eq_circleAverage F (N := n)
      fun i hi ↦ by rw [hFc, extend_val_of_le f hi, Complex.ofReal_zero]]
    calc ∑ y ∈ range n, ‖F.coeff y‖ ^ 2 = ∑ _y ∈ range n, (1 : ℝ) :=
          sum_congr rfl fun y hy ↦ by
            have hy' := Fin.val_injective.extend_apply f 0 ⟨y, mem_range.1 hy⟩
            rw [Fin.val_mk] at hy'
            rw [hFc, Complex.norm_real, Real.norm_eq_abs, hy', hf, one_pow]
      _ = n := by simp
  have hlower := sq_div_four_mul_circleAverage_le_sum_circleAverage F L
  rw [hF2] at hlower
  refine hlower.trans ((sum_le_sum hupper).trans_eq ?_)
  rw [mul_sum]

/-- For `4096 ≤ n`, the length `L = ⌊√n⌋ / 2 + 1` satisfies `4 L ≤ n`, `2 L (L - 1) ≤ n` and
`n < 4 L ^ 2`. -/
private theorem exists_four_mul_le_of_le {n : ℕ} (hn : 4096 ≤ n) :
    ∃ L, 4 * L ≤ n ∧ 2 * L * (L - 1) ≤ n ∧ n < 4 * L * L := by
  set s := Nat.sqrt n
  have hs2 : s * s ≤ n := Nat.sqrt_le n
  have hs3 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs64 : 64 ≤ s := by
    by_contra h
    have : (s + 1) * (s + 1) ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2s : 2 * (s / 2) ≤ s := by omega
  refine ⟨s / 2 + 1, ?_, ?_, ?_⟩
  · have : 2 * s + 4 ≤ s * s := by nlinarith
    omega
  · rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul h2s h2s]
  · have h := Nat.mul_self_le_mul_self (show s + 1 ≤ 2 * (s / 2 + 1) by omega)
    nlinarith

/-- Roth's lower bound: for every `n`, the discrepancy of the arithmetic progressions in
`{0, ..., n - 1}` is at least `n ^ (1 / 4) / 8`. -/
theorem rpow_div_eight_le_setSystemDisc_arithProg (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ setSystemDisc (arithProg n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow]
  set c := (n : ℝ) ^ ((1 : ℝ) / 4) / 8 with hc
  have hc4 : c ^ 4 = n / 4096 := by
    rw [hc, div_pow, one_div, ← Nat.cast_ofNat (R := ℝ) (n := 4),
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hsmall : n < 4096
  · refine le_trans ?_ (one_le_setSystemDisc_arithProg hn)
    have : c ^ 4 ≤ 1 ^ 4 := by
      rw [hc4, one_pow, div_le_one (by norm_num)]
      exact_mod_cast hsmall.le
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  obtain ⟨L, h4L, hLL, hnL⟩ := exists_four_mul_le_of_le (not_lt.1 hsmall)
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnL
  have : Nonempty (Fin n × Fin n × Fin (n + 1)) := ⟨(⟨0, hn⟩, ⟨0, hn⟩, 0)⟩
  rw [le_setSystemDisc_iff]
  intro x
  by_contra hx
  simp only [not_exists, not_le] at hx
  have hcore := sq_div_four_mul_le (fun v ↦ ((x v : ℤ) : ℝ)) (fun v ↦ abs_unit_intCast (x v))
    (fun p ↦ (hx p).le) h4L
  have hcount : (∑ i ∈ range (4 * L - 1), ((n + (L - 1) * (i + 1) : ℕ) : ℝ)) ≤
      2 * n * (4 * L - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 (sum_range_add_mul_succ_le hLL)
    rw [Nat.cast_sum] at this
    refine this.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hnLR : (n : ℝ) < 4 * L * L := by exact_mod_cast hnL
  have h1 : (L : ℝ) ^ 2 ≤ 8 * c ^ 2 * (4 * L - 1) := by
    have h := hcore.trans (mul_le_mul_of_nonneg_left hcount (sq_nonneg c))
    have h' : (L : ℝ) ^ 2 / 4 * n ≤ (8 * c ^ 2 * (4 * L - 1)) / 4 * n := by linarith
    have := le_of_mul_le_mul_right h' hnR
    linarith
  have h2 : (L : ℝ) ≤ 32 * c ^ 2 := by nlinarith [sq_nonneg c]
  have h3 : (L : ℝ) ^ 2 ≤ 1024 * c ^ 4 := by nlinarith
  rw [hc4] at h3
  nlinarith

end TauCeti
