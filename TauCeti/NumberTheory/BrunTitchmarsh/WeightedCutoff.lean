/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Abel
public import TauCeti.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Choosing the weighted sieve cutoff for Brun–Titchmarsh

For an interval of relative length `t`, the weighted sieve with `N = ⌊t⌋ + 1` terms
costs the reciprocal of the diagonal plus the primes up to the cutoff. We prove that
`Q = ⌊√(2N/3)⌋` keeps this cost below `2t/log t` for `t ≥ 20000`, given the
Montgomery–Vaughan lower bound on the unweighted diagonal. The proof allows for
rounding in both `Q` and `N`. The finite range hypothesis supplies the remaining
cutoffs down to `t = 25`.

## Reference

H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973),
Lemma 7 and Theorem 2.
-/

public section

open Finset Real
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

private theorem cutoff_log_twelve_le : log 12 ≤ 2.485 := by
  have he : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
  rw [he, log_mul (by norm_num) (by norm_num), log_pow]
  norm_num
  linarith [log_two_lt_d9, log_three_lt_d9]

private theorem cutoff_sqrt_lower {x : ℝ} (hx : 20000 ≤ x) : 140 ≤ √x := by
  rw [le_sqrt (by norm_num) (by linarith)]
  linarith

private theorem six_le_cutoff {x : ℝ} (hx : 20000 ≤ x) : 6 ≤ ⌊√(2 * x / 3)⌋₊ := by
  apply Nat.le_floor
  rw [le_sqrt (by positivity) (by positivity)]
  norm_num
  linarith

-- Rounding down costs at most 1/Q in the logarithmic term of Abel summation.
private theorem log_cutoff_lower {x q : ℝ} (hx : 20000 ≤ x)
    (hq : √(2 * x / 3) < q + 1) :
    log x / 2 - 2.697 ≤ log (q / 12) := by
  have hx0 : 0 < x := by linarith
  have hr : 115 ≤ √(2 * x / 3) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith
  have hq0 : 114 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hratio := log_le_sub_one_of_pos (by positivity : 0 < √(2 * x / 3) / q)
  rw [log_div (by positivity) hqpos.ne'] at hratio
  have hdiv : √(2 * x / 3) / q ≤ 1.009 := (div_le_iff₀ hqpos).mpr (by linarith)
  rw [log_sqrt (by positivity), log_div (by positivity) (by norm_num),
    log_mul (by norm_num) hx0.ne'] at hratio
  rw [log_div hqpos.ne' (by norm_num)]
  linarith [cutoff_log_twelve_le, log_two_gt_d9, log_three_lt_d9]

-- Combine the rational and logarithmic corrections before bounding either one.
private theorem cutoff_correction_lower {x q : ℝ} (hx : 20000 ≤ x)
    (hq : 0 ≤ q) (hqx : 3 * q ^ 2 ≤ 2 * x) :
    2.767 ≤ (log 6 + 1.07) / (1 + 9 * q / x) + log (1 + 9 * q / x) := by
  have hx0 : 0 < x := by linarith
  have hu : 9 * q / x ≤ 0.052 := by
    rw [div_le_iff₀ hx0]
    nlinarith [mul_le_mul_of_nonneg_right hx hx0.le]
  have hd : 0 < 1 + 9 * q / x := by positivity
  have h6 : 1.791 ≤ log 6 := by
    have he : (6 : ℝ) = 2 * 3 := by norm_num
    rw [he, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9, log_three_gt_d9]
  have h : 1.767 ≤ (log 6 + 1.07 - 1) / (1 + 9 * q / x) :=
    (le_div_iff₀ hd).mpr (by linarith)
  rw [sub_div, one_div] at h
  linarith [one_sub_inv_le_log_of_pos hd]

/-- Let `N ≥ 20000` and `Q = ⌊√(2N/3)⌋`. If the unweighted diagonal satisfies
`log u + 1.07 ≤ ∑_{1 ≤ n ≤ u} μ(n)²/φ(n)` for every real `u ∈ [6, Q]`, then
`log N / 2 + 0.07 ≤ N · weightedSieveDiagonal 1 Q N`. -/
theorem log_add_le_mul_weightedSieveDiagonal {Q N : ℕ} (hN : 20000 ≤ N)
    (hQ : Q = ⌊√(2 * (N : ℝ) / 3)⌋₊)
    (hS : ∀ t ∈ Set.Icc (6 : ℝ) Q, log t + 1.07 ≤
      ∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n) :
    log N / 2 + 0.07 ≤ (N : ℝ) * weightedSieveDiagonal 1 Q N := by
  have hx : (20000 : ℝ) ≤ N := by exact_mod_cast hN
  have hfloor : (Q : ℝ) ≤ √(2 * (N : ℝ) / 3) := hQ ▸ Nat.floor_le (by positivity)
  have hlt : √(2 * (N : ℝ) / 3) < Q + 1 := by rw [hQ]; exact Nat.lt_floor_add_one _
  have h6 : 6 ≤ Q := by rw [hQ]; exact six_le_cutoff hx
  have hsq : 3 * (Q : ℝ) ^ 2 ≤ 2 * N := by
    rw [le_sqrt (by positivity) (by positivity)] at hfloor
    linarith
  refine le_trans ?_ (le_mul_weightedSieveDiagonal_six_of_log_le h6 hsq hS)
  linarith [log_cutoff_lower hx hlt, cutoff_correction_lower hx (Nat.cast_nonneg Q) hsq]

-- A tangent bound at 12 for the logarithm of the fourth root controls the
-- product of the two logarithmic denominators in the cost comparison.
private theorem cutoff_log_sq_le {x : ℝ} (hx : 20000 ≤ x) :
    (log x + 0.14) ^ 2 ≤ 0.81 * √x := by
  have hx0 : 0 < x := by linarith
  have hs := cutoff_sqrt_lower hx
  have ht : 11 ≤ √√x := by rw [le_sqrt (by norm_num) (by positivity)]; linarith
  have h := log_le_sub_one_of_pos (by positivity : 0 < √√x / 12)
  rw [log_div (by positivity) (by norm_num), log_sqrt (by positivity), log_sqrt hx0.le] at h
  have hlog : 0 ≤ log x := log_nonneg (by linarith)
  have he : log x + 0.14 ≤ 0.9 * √√x := by linarith [cutoff_log_twelve_le]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  norm_num

private theorem cutoff_primeCounting_le {Q : ℕ} {x : ℝ} (hx : 20000 ≤ x)
    (hQ : (Q : ℝ) ≤ √(2 * x / 3)) :
    (Nat.primeCounting Q : ℝ) ≤ 0.3 * √x := by
  have hx0 : 0 < x := by linarith
  have hs := cutoff_sqrt_lower hx
  have hq : (Q : ℝ) ≤ 0.82 * √x := by
    refine hQ.trans ?_
    rw [sqrt_le_iff, mul_pow, sq_sqrt hx0.le]
    exact ⟨by positivity, by linarith⟩
  have hp : 3 * (Nat.primeCounting Q : ℝ) ≤ Q + 9 := by
    exact_mod_cast Nat.three_mul_primeCounting_le_add_nine Q
  linarith

private theorem cutoff_cost_le {x p : ℝ} (hx : 20000 ≤ x) (hp : p ≤ 0.3 * √x) :
    2 * x / (log x + 0.14) + p ≤ 2 * (x - 1) / log x := by
  have hx0 : 0 < x := by linarith
  have hs := cutoff_sqrt_lower hx
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr (by linarith [exp_one_lt_three])
  have hl0 : 0 < log x := by linarith
  have hsq := cutoff_log_sq_le hx
  have hcost : p * log x * (log x + 0.14) ≤ 0.243 * x := by
    calc
      _ ≤ 0.3 * √x * (log x + 0.14) * (log x + 0.14) := by gcongr; linarith
      _ = 0.3 * √x * (log x + 0.14) ^ 2 := by ring
      _ ≤ 0.3 * √x * (0.81 * √x) := by gcongr
      _ = _ := by nlinarith [sq_sqrt hx0.le]
  have hsmall : 2 * (log x + 0.14) ≤ 0.037 * x := by
    nlinarith [sq_sqrt hx0.le, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)]
  field_simp
  linarith

/-- Let `N ≥ 20000` and `Q = ⌊√(2N/3)⌋`. If the unweighted diagonal satisfies
`log u + 1.07 ≤ ∑_{1 ≤ n ≤ u} μ(n)²/φ(n)` for every real `u ∈ [6, Q]`, then
`(weightedSieveDiagonal 1 Q N)⁻¹ + π(Q) ≤ 2(N − 1)/log N`. -/
theorem inv_weightedSieveDiagonal_add_primeCounting_le {Q N : ℕ} (hN : 20000 ≤ N)
    (hQ : Q = ⌊√(2 * (N : ℝ) / 3)⌋₊)
    (hS : ∀ t ∈ Set.Icc (6 : ℝ) Q, log t + 1.07 ≤
      ∑ n ∈ Icc 1 ⌊t⌋₊, (μ n : ℝ) ^ 2 / φ n) :
    (weightedSieveDiagonal 1 Q N)⁻¹ + Nat.primeCounting Q ≤
      2 * ((N : ℝ) - 1) / log N := by
  have hx : (20000 : ℝ) ≤ N := by exact_mod_cast hN
  have hfloor : (Q : ℝ) ≤ √(2 * (N : ℝ) / 3) := hQ ▸ Nat.floor_le (by positivity)
  have hl : 0 < log N := log_pos (by linarith)
  have hd := log_add_le_mul_weightedSieveDiagonal hN hQ hS
  have hpos : 0 < weightedSieveDiagonal 1 Q N := by
    rw [hQ]
    exact weightedSieveDiagonal_pos 1 N (le_trans (by decide : 1 ≤ 6) (six_le_cutoff hx))
  refine le_trans (add_le_add_left ?_ _) (cutoff_cost_le hx (cutoff_primeCounting_le hx hfloor))
  field_simp
  linarith

/-- The finite-range hypothesis for Brun–Titchmarsh asserts that for every integer
`25 ≤ n ≤ 20000` there is an integer `Q ≥ 2` with
`(weightedSieveDiagonal 1 Q (n + 1))⁻¹ + π(Q) ≤ 2n/log n`. -/
def BrunTitchmarshFiniteRange : Prop :=
  ∀ n : ℕ, 25 ≤ n → n ≤ 20000 → ∃ Q : ℕ, 2 ≤ Q ∧
    (weightedSieveDiagonal 1 Q (n + 1))⁻¹ + Nat.primeCounting Q ≤ 2 * (n : ℝ) / log n

/-- The finite-range input is equivalent to a cutoff bound at each integer from
`25` through `20000`. -/
theorem brunTitchmarshFiniteRange_iff :
    BrunTitchmarshFiniteRange ↔
      ∀ n : ℕ, 25 ≤ n → n ≤ 20000 → ∃ Q : ℕ, 2 ≤ Q ∧
        (weightedSieveDiagonal 1 Q (n + 1))⁻¹ + Nat.primeCounting Q ≤ 2 * (n : ℝ) / log n :=
  Iff.rfl

/-- For a real relative length `t ≥ 25`, let `N = ⌊t⌋ + 1`. Assume
`BrunTitchmarshFiniteRange` and the unweighted diagonal bound
`log u + 1.07 ≤ ∑_{1 ≤ n ≤ u} μ(n)²/φ(n)` for every real `u ∈ [6, √(2N/3)]`.
Then some integer `Q ≥ 2` satisfies
`(weightedSieveDiagonal 1 Q N)⁻¹ + π(Q) ≤ 2t/log t`. -/
theorem exists_weightedSieveDiagonal_cutoff (hE : BrunTitchmarshFiniteRange)
    {t : ℝ} (ht : 25 ≤ t)
    (hS : ∀ u ∈ Set.Icc (6 : ℝ) (√(2 * ((⌊t⌋₊ : ℝ) + 1) / 3)), log u + 1.07 ≤
      ∑ n ∈ Icc 1 ⌊u⌋₊, (μ n : ℝ) ^ 2 / φ n) :
    ∃ Q : ℕ, 2 ≤ Q ∧ (weightedSieveDiagonal 1 Q (⌊t⌋₊ + 1))⁻¹ + Nat.primeCounting Q ≤
      2 * t / log t := by
  have hn : 25 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; exact ht)
  have hn' : (25 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have htlog : 0 < log t := log_pos (by linarith)
  by_cases hsmall : ⌊t⌋₊ ≤ 20000
  · obtain ⟨Q, hQ, h⟩ := brunTitchmarshFiniteRange_iff.mp hE _ hn hsmall
    refine ⟨Q, hQ, h.trans ?_⟩
    have hmono := log_div_self_antitoneOn
      (Set.mem_Ici.mpr (exp_one_lt_three.le.trans (by linarith : (3 : ℝ) ≤ ⌊t⌋₊)))
      (Set.mem_Ici.mpr (by linarith [exp_one_lt_three] : exp 1 ≤ t))
      (Nat.floor_le (by linarith))
    have hlog : 0 < log ⌊t⌋₊ := log_pos (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hmono
    rw [div_le_div_iff₀ hlog htlog]
    linarith
  let Q := ⌊√(2 * ((⌊t⌋₊ : ℝ) + 1) / 3)⌋₊
  have hx : 20000 ≤ (⌊t⌋₊ : ℝ) + 1 := by
    exact_mod_cast (by omega : 20000 ≤ ⌊t⌋₊ + 1)
  have hQ : 2 ≤ Q := le_trans (by decide : 2 ≤ 6) (six_le_cutoff hx)
  have he : Q = ⌊√(2 * (↑(⌊t⌋₊ + 1) : ℝ) / 3)⌋₊ := by simp [Q]
  have h := inv_weightedSieveDiagonal_add_primeCounting_le (by omega) he
    (fun u hu ↦ hS u ⟨hu.1, hu.2.trans (Nat.floor_le (by positivity))⟩)
  rw [Nat.cast_add_one, add_sub_cancel_right] at h
  refine ⟨Q, hQ, h.trans ?_⟩
  have hfloor := Nat.floor_le (by linarith : 0 ≤ t)
  exact div_le_div₀ (by linarith) (by linarith) htlog (log_le_log (by linarith) hlt.le)

end TauCeti
