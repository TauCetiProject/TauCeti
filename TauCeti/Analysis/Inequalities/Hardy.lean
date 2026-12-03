/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb

/-!
# Hardy's inequality for finite sections

For `p > 1`, real numbers `aₙ ≥ 0` and every `N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)`
satisfy

`∑_{n < N} αₙ ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`.

Only the terms `aₙ` with `n < N` enter, so nonnegativity is needed only for them. This file does
not prove that the constant `(p / (p - 1)) ^ p` is best possible.

## Main results

* `TauCeti.sum_range_hardy_rpow_le_mul_sum`: Elliott's telescoped inequality
  `(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)` for `p ≥ 0` when `aₙ ≥ 0` for `n < N`.
* `TauCeti.sum_range_hardy_le`: Hardy's inequality for finite sections, for `a` nonnegative.
* `TauCeti.sum_range_hardy_le_of_forall_mem_range`: the same inequality when `aₙ ≥ 0` only for
  `n < N`.

## Proof route

Elliott's proof. Writing `aₙ = (n + 1) αₙ - n αₙ₋₁` and applying the weighted AM–GM inequality
(`Real.geom_mean_le_arith_mean2_weighted`) to `αₙ ^ p` and `αₙ₋₁ ^ p` with weights
`(p - 1) / p` and `1 / p` gives
`(p - 1) αₙ ^ p - p aₙ αₙ ^ (p - 1) ≤ n αₙ₋₁ ^ p - (n + 1) αₙ ^ p`. Summing over `n < N`, the right
side telescopes to `-N α_{N-1} ^ p ≤ 0`, so `(p - 1) ∑ αₙ ^ p ≤ p ∑ aₙ αₙ ^ (p - 1)`. Hölder's
inequality (`Real.inner_le_Lp_mul_Lq_of_nonneg`) with the exponents `p` and `p / (p - 1)` bounds
the right side by `p (∑ aₙ ^ p) ^ (1 / p) (∑ αₙ ^ p) ^ ((p - 1) / p)`, and absorbing the factor
`(∑ αₙ ^ p) ^ ((p - 1) / p)` (`Real.le_rpow_mul_of_le_mul_rpow_mul_rpow`) gives the result.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  equation (9.8.4), p. 241, in Elliott's proof of Theorem 326, pp. 240–241.
-/

public section

open Finset

namespace TauCeti

/-- Elliott's pointwise step. With `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)` and `aₖ ≥ 0` for `k ≤ n`,
`(p - 1) αₙ ^ p - p aₙ αₙ ^ (p - 1) ≤ n αₙ₋₁ ^ p - (n + 1) αₙ ^ p`, where `n - 1` is truncated
subtraction (the term `n αₙ₋₁ ^ p` vanishes at `n = 0`). -/
private theorem hardy_step {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (n : ℕ) (ha : ∀ k ≤ n, 0 ≤ a k) :
    (p - 1) * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p -
        p * (a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) ≤
      (n : ℝ) * ((∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1)) ^ p -
        ((n : ℝ) + 1) * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) :=
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by have := mem_range.1 hk; omega)) (by positivity)
  have hy0 : 0 ≤ (∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1) :=
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by have := mem_range.1 hk; omega)) (by positivity)
  generalize hx : (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) = x at hx0 ⊢
  generalize hy : (∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1) = y at hy0 ⊢
  -- `aₙ = (n + 1) x - n y`.
  have han : a n = ((n : ℝ) + 1) * x - n * y := by
    rw [← hx, ← hy]
    rcases n with _ | m
    · simp
    · have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, sum_range_succ (n := m + 1)]
      push_cast
      field_simp
      ring
  have hsplit : x ^ p = x ^ (p - 1) * x := by
    have h := Real.rpow_add' hx0 (show (p - 1) + 1 ≠ 0 by linarith)
    rwa [sub_add_cancel, Real.rpow_one] at h
  -- Young's inequality `p x ^ (p - 1) y ≤ (p - 1) x ^ p + y ^ p`.
  have hyoung := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
    (p₁ := x ^ p) (p₂ := y ^ p) (div_nonneg (by linarith) hp0.le) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  have hx' : (x ^ p) ^ ((p - 1) / p) = x ^ (p - 1) := by
    rw [← Real.rpow_mul hx0]; congr 1; field_simp
  have hy' : (y ^ p) ^ (1 / p) = y := by
    rw [← Real.rpow_mul hy0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hx', hy'] at hyoung
  have hyoung' : p * (x ^ (p - 1) * y) ≤ (p - 1) * x ^ p + y ^ p := by
    have h := mul_le_mul_of_nonneg_left hyoung hp0.le
    have e : p * ((p - 1) / p * x ^ p + 1 / p * y ^ p) = (p - 1) * x ^ p + y ^ p := by
      field_simp
    linarith
  have key : (p - 1) * x ^ p - p * ((((n : ℝ) + 1) * x - n * y) * x ^ (p - 1)) =
      (p - 1) * x ^ p - p * ((n : ℝ) + 1) * x ^ p + n * (p * (x ^ (p - 1) * y)) := by
    rw [hsplit]; ring
  rw [han, key]
  nlinarith [mul_le_mul_of_nonneg_left hyoung' (Nat.cast_nonneg (α := ℝ) n)]

/-- **Elliott's telescoped inequality.** For `p ≥ 0`, every `N` and real numbers `aₙ` with `aₙ ≥ 0`
for `n < N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)` satisfy
`(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)`. -/
theorem sum_range_hardy_rpow_le_mul_sum {p : ℝ} (hp : 0 ≤ p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    (p - 1) * ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      p * ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1) := by
  have hα0 : ∀ n ∈ range N, 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) := fun n hn ↦
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by simp only [mem_range] at hk hn ⊢; omega))
      (by positivity)
  -- For `p ≤ 1` the left side is `≤ 0` and the right side is `≥ 0`.
  rcases le_or_gt p 1 with hp1 | hp
  · have hL : 0 ≤ ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p :=
      sum_nonneg fun n hn ↦ Real.rpow_nonneg (hα0 n hn) p
    have hR : 0 ≤ ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1) :=
      sum_nonneg fun n hn ↦ mul_nonneg (ha n hn) (Real.rpow_nonneg (hα0 n hn) _)
    nlinarith
  have hsum := sum_le_sum fun n (hn : n ∈ range N) ↦ hardy_step hp n fun k hk ↦
    ha k (mem_range.2 (lt_of_le_of_lt hk (mem_range.1 hn)))
  -- The right sides telescope to `-N α_{N-1} ^ p`.
  have hu := sum_range_sub' (fun n : ℕ ↦
    (n : ℝ) * ((∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1)) ^ p) N
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_mul,
    zero_sub] at hu
  have hrem : 0 ≤ (N : ℝ) * ((∑ k ∈ range (N - 1 + 1), a k) / (((N - 1 : ℕ) : ℝ) + 1)) ^ p := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hα := hα0 (N - 1) (mem_range.2 (by omega))
    exact mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hα p)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- **Hardy's inequality for finite sections.** For `p > 1`, real numbers `aₙ ≥ 0` and every `N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hα0 : ∀ n, 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) := fun n ↦
    div_nonneg (sum_nonneg fun k _ ↦ ha k) (by positivity)
  have htel := sum_range_hardy_rpow_le_mul_sum hp0.le (N := N) fun n _ ↦ ha n
  -- Hölder's inequality with the exponents `p` and `p / (p - 1)`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) hpq (f := a)
    (g := fun n ↦ ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) (fun n _ ↦ ha n)
    (fun n _ ↦ Real.rpow_nonneg (hα0 n) _)
  have hpow : ∀ n, (((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) ^ (p / (p - 1)) =
      ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p := fun n ↦ by
    rw [← Real.rpow_mul (hα0 n)]; congr 1; field_simp
  have hq : 1 / (p / (p - 1)) = 1 - p⁻¹ := by field_simp
  simp only [hpow, hq, one_div] at hhold
  -- Divide by `p - 1`, then absorb the factor `(∑ αₙ ^ p) ^ (1 - 1/p)`.
  have hdiv := htel.trans (mul_le_mul_of_nonneg_left hhold hp0.le)
  refine Real.le_rpow_mul_of_le_mul_rpow_mul_rpow hp0 (by positivity)
    (sum_nonneg fun n _ ↦ Real.rpow_nonneg (ha n) p) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith

/-- **Hardy's inequality for finite sections, local form.** For `p > 1`, every `N` and real
numbers `aₙ` with `aₙ ≥ 0` for `n < N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le_of_forall_mem_range {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  -- Apply the global form to `max aₙ 0`, which agrees with `a` below `N`.
  have h := sum_range_hardy_le hp (a := fun k ↦ max (a k) 0) (fun n ↦ le_max_right _ _) N
  have hk : ∀ k < N, max (a k) 0 = a k := fun k hk ↦ max_eq_left (ha k (mem_range.2 hk))
  have hl : ∀ n ∈ range N, ∑ k ∈ range (n + 1), max (a k) 0 = ∑ k ∈ range (n + 1), a k :=
    fun n hn ↦ sum_congr rfl fun k hk' ↦ hk k (by simp only [mem_range] at hn hk'; omega)
  have hr : ∑ n ∈ range N, max (a n) 0 ^ p = ∑ n ∈ range N, a n ^ p :=
    sum_congr rfl fun n hn ↦ by rw [hk n (mem_range.1 hn)]
  rwa [sum_congr rfl fun n hn ↦ by rw [hl n hn], hr] at h

end TauCeti
