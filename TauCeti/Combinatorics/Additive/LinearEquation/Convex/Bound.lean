/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameters for Behrend's construction for convex equations

Behrend's construction for an equation `a₁x₁ + ⋯ + a_kx_k = b y` with positive coefficients of
sum `b ≥ 2` takes the points of a large sphere in `{0, …, d - 1}ⁿ` and maps them to `ℕ` by the
base-`D` digit map, `D = b (d - 1) + 1`. This file chooses `n` and `d`.

## Main results

* `TauCeti.exists_mul_sub_one_add_one_pow_le_and_mul_exp_le`: for `b ≥ 2`, `β = log (2b)`,
  `C = 3 √(2β)` and `log N ≥ C²`, there are `n` and `d` with `(b (d - 1) + 1)ⁿ ≤ N` and
  `N exp (-C √(log N)) ≤ dⁿ / (n d²)`.

The choice is `n = ⌈x⌉`, `x = √(2 log N / β)`, and `d = ⌊N^(1/n) / b⌋`. Then `n β ≤ log N`, so
`N^(1/n) ≥ 2b`, hence `d ≥ N^(1/n) / (2b)` and `b (d - 1) + 1 ≤ b d ≤ N^(1/n)`. Writing
`L = log N`, so that `β x² = 2L` and `C √L = 3 β x`, the bound follows from
`L - 3 β x ≤ (n - 2) (L / n - β) - x` and `n ≤ exp x`.
-/

public section

open Real

namespace TauCeti

/-- For `b ≥ 2`, `log (2 b) > 1`. -/
private lemma one_lt_log_two_mul {b : ℕ} (hb : 2 ≤ b) : 1 < log (2 * b) := by
  have : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [lt_log_iff_exp_lt (by positivity)]
  linarith [exp_one_lt_three]

/-- `√(2β) √L = β √(2L/β)`. -/
private lemma sqrt_two_mul_mul_sqrt {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) :
    √(2 * β) * √L = β * √(2 * L / β) := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity),
    sq_sqrt hL, sq_sqrt (by positivity)]
  field_simp

/-- The real inequality behind the bound: with `β x² = 2L` and `x ≤ n < x + 1`,
`L - 3 β x ≤ (n - 2) (L / n - β) - x`. -/
private lemma sub_le_mul_sub_sub {β L x : ℝ} {n : ℕ} (hβ : 1 < β) (hx : 6 ≤ x)
    (hL : β * x ^ 2 = 2 * L) (hxn : x ≤ n) (hnx : (n : ℝ) < x + 1) :
    L - 3 * β * x ≤ ((n : ℝ) - 2) * (L / n - β) - x := by
  have hn : (0 : ℝ) < n := by linarith
  have ht : 2 * (L / n) ≤ β * x := by
    rw [mul_div_assoc', div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hxn (by positivity : 0 ≤ β * x)]
  have : ((n : ℝ) - 2) * (L / n - β) = L - 2 * (L / n) - (n - 2) * β := by
    field_simp
  rw [this]
  nlinarith

/-- With `β x² = 2L`, `x ≥ 6` and `n < x + 1`, `n β ≤ L`. -/
private lemma mul_le_of_lt_add_one {β L x : ℝ} {n : ℕ} (hβ : 0 < β) (hx : 6 ≤ x)
    (hL : β * x ^ 2 = 2 * L) (hnx : (n : ℝ) < x + 1) : n * β ≤ L := by
  nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ x ^ 2 / 2 by nlinarith) hβ.le]

/-- If `6 ≤ x ≤ n`, then `2 ≤ n`. -/
private lemma two_le_of_le_natCast {x : ℝ} {n : ℕ} (hx : 6 ≤ x) (hxn : x ≤ n) : 2 ≤ n := by
  exact_mod_cast (show (2 : ℝ) ≤ n by linarith)

/-- If `exp (L / n - β) ≤ e`, then `exp (L - 3 β x) ≤ e ^ (n - 2) / n`. -/
private lemma exp_le_pow_div {β L x e : ℝ} {n : ℕ} (hβ : 1 < β) (hx : 6 ≤ x)
    (hL : β * x ^ 2 = 2 * L) (hxn : x ≤ n) (hnx : (n : ℝ) < x + 1)
    (he : exp (L / n - β) ≤ e) : exp (L - 3 * β * x) ≤ e ^ (n - 2) / n := by
  have h2 : 2 ≤ n := two_le_of_le_natCast hx hxn
  calc exp (L - 3 * β * x) ≤ exp (((n - 2 : ℕ) : ℝ) * (L / n - β) - x) := by
        rw [Nat.cast_sub h2, Nat.cast_two]
        exact exp_le_exp.2 (sub_le_mul_sub_sub hβ hx hL hxn hnx)
    _ = exp (L / n - β) ^ (n - 2) / exp x := by rw [exp_sub, exp_natCast_mul]
    _ ≤ e ^ (n - 2) / n := by
        have : 0 ≤ e := (exp_pos _).le.trans he
        gcongr
        linarith [add_one_le_exp x]

/-- With `x = √(2L/β)` and `L ≥ (3 √(2β))²`: `x ≥ 6`, `β x² = 2L` and `3 √(2β) √L = 3 β x`. -/
private lemma sqrt_div_facts {β L : ℝ} (hβ : 0 < β) (hL : (3 * √(2 * β)) ^ 2 ≤ L) :
    6 ≤ √(2 * L / β) ∧ β * √(2 * L / β) ^ 2 = 2 * L ∧
      3 * √(2 * β) * √L = 3 * β * √(2 * L / β) := by
  rw [mul_pow, sq_sqrt (by positivity)] at hL
  have hL0 : 0 ≤ L := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ hβ]
    linarith
  · rw [sq_sqrt (by positivity)]
    field_simp
  · rw [mul_assoc, sqrt_two_mul_mul_sqrt hβ hL0, mul_assoc]

/-- If `b d ≤ y` and `y ^ n = N`, then `(b (d - 1) + 1) ^ n ≤ N`. -/
private lemma pow_le_of_mul_le {b d n N : ℕ} {y : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hy : (b : ℝ) * d ≤ y) (hyN : y ^ n = N) : (b * (d - 1) + 1) ^ n ≤ N := by
  have hbd : b * (d - 1) + 1 ≤ b * d := by
    rw [Nat.mul_sub_one]
    have := Nat.le_mul_of_pos_right b hd
    omega
  have hD : ((b * (d - 1) + 1 : ℕ) : ℝ) ≤ y :=
    le_trans (show ((b * (d - 1) + 1 : ℕ) : ℝ) ≤ ((b * d : ℕ) : ℝ) by exact_mod_cast hbd)
      (by push_cast; exact hy)
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) hD n
  rw [hyN] at this
  exact_mod_cast this

/-- **Parameters for Behrend's construction.** For `b ≥ 2` and `log N ≥ C²`, where
`C = 3 √(2 log (2b))`, there are `n` and `d` with `(b (d - 1) + 1) ^ n ≤ N` and
`N exp (-C √(log N)) ≤ dⁿ / (n d²)`. -/
theorem exists_mul_sub_one_add_one_pow_le_and_mul_exp_le {b N : ℕ} (hb : 2 ≤ b)
    (hN : (3 * √(2 * Real.log (2 * b))) ^ 2 ≤ Real.log N) :
    ∃ n d : ℕ, (b * (d - 1) + 1) ^ n ≤ N ∧
      (N : ℝ) * Real.exp (-(3 * √(2 * Real.log (2 * b))) * √(Real.log N)) ≤
        ((d ^ n : ℕ) / (n * d ^ 2 : ℕ) : ℝ) := by
  have hβ : 1 < log (2 * b) := one_lt_log_two_mul hb
  obtain ⟨hx, hxL, hC⟩ := sqrt_div_facts (by linarith) hN
  set β := log (2 * b)
  set L := log N
  set x := √(2 * L / β)
  have hxn : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hnx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  set n := ⌈x⌉₊
  have hn : (0 : ℝ) < n := by linarith
  have h2 : 2 ≤ n := two_le_of_le_natCast hx hxn
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · nlinarith [show L = 0 by simp [L, h]]
    · exact_mod_cast h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set y := (N : ℝ) ^ ((n : ℝ)⁻¹)
  have hy : exp (L / n - β) = y / b / 2 := by
    have hyL : y = exp (L / n) := by
      rw [div_eq_mul_inv]
      exact rpow_def_of_pos hN0 _
    rw [exp_sub, ← hyL, exp_log (by positivity)]
    ring
  have hyb : 2 ≤ y / b := by
    have : β ≤ L / n := by
      rw [le_div_iff₀' hn]
      exact mul_le_of_lt_add_one (by linarith) hx hxL hnx
    linarith [one_le_exp (sub_nonneg.2 this)]
  set d := ⌊y / b⌋₊
  have hdy : (d : ℝ) ≤ y / b := Nat.floor_le (by linarith)
  have hdl : y / b < d + 1 := Nat.lt_floor_add_one _
  have hd2 : 2 ≤ d := Nat.le_floor (by exact_mod_cast hyb)
  refine ⟨n, d, pow_le_of_mul_le (y := y) (by omega) (by omega) ?_ ?_, ?_⟩
  · rw [le_div_iff₀ hb0] at hdy
    linarith
  · exact rpow_inv_natCast_pow hN0.le (by omega)
  calc (N : ℝ) * exp (-(3 * √(2 * β)) * √L) = exp (L - 3 * β * x) := by
        rw [neg_mul, hC, sub_eq_add_neg, exp_add, exp_log hN0]
    _ ≤ d ^ (n - 2) / n := exp_le_pow_div hβ hx hxL hxn hnx (by rw [hy]; linarith)
    _ = ((d ^ n : ℕ) / (n * d ^ 2 : ℕ) : ℝ) := by
        push_cast
        rw [← pow_sub_mul_pow (d : ℝ) h2]
        field_simp

end TauCeti
