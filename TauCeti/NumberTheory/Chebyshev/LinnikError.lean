/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# Relative explicit-formula errors in Linnik's range

At height `T = q² exp (√(log x))`, four errors in the truncated explicit formula fit inside
the depleted Chebyshev main term. In the bounded sum

`x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 + √x * log x * log (q * (T + 2)) ^ 2 + log q * log x`

the summands are, in order:
* `x / T * log (q * x) ^ 2`, the truncation error;
* `T * log (q * x) ^ 3`, the endpoint error;
* `√x * log x * log (q * (T + 2)) ^ 2`, the error from zeros with small real part;
* `log q * log x`, the change-of-level error.

The factor `q²` in `T` compensates for dividing by a main term which can be as small as a
constant times `x / q^(7/4)`. In fact it works down to the scale `x / q²`, giving a relative bound
even with an exceptional gap of order `1/q`. The bound still saves an exponential in `√(log x)`.

For the use of relative errors and the exceptional main term, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339, §4,
and Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

namespace TauCeti

open _root_.Real

-- Taking logarithms compares the height `q² exp (√(log x))` with `√x`.
private theorem sq_mul_exp_sqrt_log_le_sqrt_iff {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    q ^ 2 * exp (√(log x)) ≤ √x ↔ 2 * log q + √(log x) ≤ log x / 2 := by
  rw [← log_le_log_iff (by positivity) (sqrt_pos_of_pos hx),
    log_mul (pow_ne_zero 2 hq.ne') (exp_ne_zero _), log_pow, log_exp, log_sqrt hx.le,
    Nat.cast_ofNat]

/-- In the range `q^16 ≤ x` and `exp 16 ≤ x`, the height `q² exp (√(log x))` is between
`2` and `√x`. -/
theorem sq_mul_exp_sqrt_log_mem_Icc {q x : ℝ} (hq : 1 ≤ q) (hx : exp 16 ≤ x)
    (hqx : q ^ (16 : ℕ) ≤ x) : q ^ 2 * exp (√(log x)) ∈ Set.Icc 2 (√x) := by
  have hx₀ := (exp_pos _).trans_le hx
  have hq₀ := zero_lt_one.trans_le hq
  have hL : 16 ≤ log x := (le_log_iff_exp_le hx₀).2 hx
  have hqL := log_le_log (pow_pos hq₀ 16) hqx
  rw [log_pow] at hqL
  have hv : 4 ≤ √(log x) := le_sqrt_of_sq_le (by norm_num; linarith)
  have hvsq := sq_sqrt (by linarith : 0 ≤ log x)
  refine ⟨?_, ?_⟩
  · exact (show 2 ≤ exp (√(log x)) by linarith [add_one_le_exp (√(log x))]).trans
      (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hq))
  · rw [sq_mul_exp_sqrt_log_le_sqrt_iff hq₀ hx₀]
    norm_num at hqL
    nlinarith only [hvsq, hqL, mul_nonneg (show 0 ≤ √(log x) by positivity) (sub_nonneg.mpr hv)]

-- Apart from the degenerate endpoint, the height comparison already forces the lower cutoff.
private theorem exp_four_le_of_sq_mul_exp_sqrt_log_le_sqrt {q x : ℝ} (hq : 1 ≤ q) (hx : 1 < x)
    (hT : q ^ 2 * exp (√(log x)) ≤ √x) : exp 4 ≤ x := by
  have hq₀ := zero_lt_one.trans_le hq
  have hx₀ := zero_lt_one.trans hx
  have h := (sq_mul_exp_sqrt_log_le_sqrt_iff hq₀ hx₀).mp hT
  have hL := log_pos hx
  have hv := sqrt_pos_of_pos hL
  have hsq := sq_sqrt hL.le
  have hle : 2 * √(log x) ≤ √(log x) * √(log x) := by nlinarith [log_nonneg hq]
  have hv₂ : 2 ≤ √(log x) := le_of_mul_le_mul_right hle hv
  exact (le_log_iff_exp_le hx₀).mp (by nlinarith)

-- Collect the four errors with a common logarithmic factor before choosing the height.
private theorem perron_errors_le_envelope {q x T : ℝ} (hq : 1 ≤ q) (hx : exp 4 ≤ x)
    (hqT : q ≤ T) (hT : T ≤ √x) :
    x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 +
        √x * log x * log (q * (T + 2)) ^ 2 + log q * log x ≤
      (x / T + 3 * √x) * log (q * x) ^ 3 := by
  have hx₀ := (exp_pos _).trans_le hx
  have hq₀ := zero_lt_one.trans_le hq
  have hL : 4 ≤ log x := (le_log_iff_exp_le hx₀).2 hx
  have hTx : T + 2 ≤ x := by
    have hh : 2 ≤ √x := le_sqrt_of_sq_le (by linarith [add_one_le_exp (4 : ℝ)])
    nlinarith only [hT, sq_sqrt hx₀.le, mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hh), hh]
  have hlog := log_mul hq₀.ne' hx₀.ne'
  have hu := log_nonneg hq
  have hw : 1 ≤ log (q * x) := by linarith
  have hw₀ := zero_le_one.trans hw
  have hLw : log x ≤ log (q * x) := by linarith
  have hT₂ : 1 ≤ T + 2 := by linarith
  have hsmall : 0 ≤ log (q * (T + 2)) := log_nonneg (one_le_mul_of_one_le_of_one_le hq hT₂)
  have hlarge : log (q * (T + 2)) ≤ log (q * x) := log_le_log (by positivity) (by gcongr)
  have hpow : log (q * x) ^ 2 ≤ log (q * x) ^ 3 := pow_le_pow_right₀ hw (by decide)
  have h₁ := mul_le_mul_of_nonneg_left hpow (div_nonneg hx₀.le (by linarith : 0 ≤ T))
  have h₂ := mul_le_mul_of_nonneg_right hT (pow_nonneg hw₀ 3)
  have h₃ : √x * log x * log (q * (T + 2)) ^ 2 ≤ √x * log (q * x) ^ 3 := by
    calc
      _ ≤ √x * log (q * x) * log (q * x) ^ 2 := by gcongr
      _ = _ := by ring
  have h₄ : log q * log x ≤ √x * log (q * x) ^ 3 := by
    have hq' : log q ≤ q := (log_le_sub_one_of_pos hq₀).trans (by linarith)
    exact mul_le_mul (hq'.trans (hqT.trans hT)) (hLw.trans
      ((le_self_pow₀ hw (by decide : 2 ≠ 0)).trans hpow)) (by linarith) (sqrt_nonneg _)
  rw [add_mul, mul_assoc]
  linarith only [h₁, h₂, h₃, h₄]

/-- The four explicit-formula errors listed in the module docstring (truncation, endpoint, zeros
with small real part, change of level) at height `T = q² exp (√(log x))` decay uniformly on the
scale `x / q²` when `T ≤ √x`. -/
theorem perron_errors_le_mul_exp_neg_sqrt_log {q x : ℝ} (hq : 1 ≤ q)
    (hT : q ^ 2 * exp (√(log x)) ≤ √x) :
    let T := q ^ 2 * exp (√(log x))
    x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 +
        √x * log x * log (q * (T + 2)) ^ 2 + log q * log x ≤
      (32 * ((6 : ℕ).factorial / (1 / 2 : ℝ) ^ 6)) * (x / q ^ 2) * exp (-√(log x) / 2) := by
  intro T
  have hqT : q ≤ T := (le_self_pow₀ hq (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.2 (sqrt_nonneg _)))
  have hx₁ : 1 ≤ x := one_le_sqrt.mp (hq.trans (hqT.trans hT))
  rcases hx₁.eq_or_lt with rfl | hx₁'
  · -- At `q = x = 1` every error term contains a factor `log 1 = 0`.
    obtain rfl : q = 1 := hq.antisymm' (by simpa using hqT.trans hT)
    simp only [log_one, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, add_zero]
    positivity
  have hx := exp_four_le_of_sq_mul_exp_sqrt_log_le_sqrt hq hx₁' hT
  have hx₀ := zero_lt_one.trans hx₁'
  have hq₀ := zero_lt_one.trans_le hq
  have hL := (le_log_iff_exp_le hx₀).2 hx
  have hsx : √x ≤ x := sqrt_le_self_iff.mpr (Or.inr hx₁'.le)
  have hsxT : √x ≤ x / T := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hT (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx₀.le)
  have hux := log_le_log hq₀ (hqT.trans (hT.trans hsx))
  have hlog := log_mul hq₀.ne' hx₀.ne'
  have hw : 0 ≤ log (q * x) := by linarith [log_nonneg hq]
  let v := √(log x)
  have hv : v ^ 2 = log x := sq_sqrt (by linarith)
  have hpoly : log (q * x) ^ 3 ≤ 8 * v ^ 6 := by
    rw [show (8 : ℝ) * v ^ 6 = (2 * v ^ 2) ^ 3 by ring, hv]
    exact pow_le_pow_left₀ hw (by linarith) 3
  have hdiv : x / T = x / q ^ 2 * exp (-v) := by rw [exp_neg, ← div_eq_mul_inv, div_div]
  calc
    _ ≤ (x / T + 3 * √x) * log (q * x) ^ 3 := perron_errors_le_envelope hq hx hqT hT
    _ ≤ (x / T + 3 * (x / T)) * (8 * v ^ 6) :=
      mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hsxT (by norm_num : (0 : ℝ) ≤ 3)) _)
        hpoly (pow_nonneg hw _) (by positivity)
    _ = 32 * (x / q ^ 2) * (v ^ 6 * exp (-(1 / 2 : ℝ) * v)) * exp (-v / 2) := by
      have he : exp (-(1 / 2 : ℝ) * v) * exp (-v / 2) = exp (-v) := by rw [← exp_add]; ring_nf
      rw [hdiv, mul_assoc (32 * (x / q ^ 2)), mul_assoc (v ^ 6), he]
      ring
    _ ≤ _ := by
      have hp := pow_mul_exp_neg_mul_le (a := 1 / 2) (by norm_num) (sqrt_nonneg (log x)) 6
      calc
        _ ≤ 32 * (x / q ^ 2) * ((6 : ℕ).factorial / (1 / 2 : ℝ) ^ 6) * exp (-v / 2) := by
          gcongr
        _ = _ := by ring

/-- Relative to the Chebyshev main term `(x - a * x^β/β) / φ(q)`, the four explicit-formula errors
listed in the module docstring (truncation, endpoint, zeros with small real part, change of level)
at height `q² exp (√(log x))` save `exp (-√(log x)/2)`. The constant is uniform in the level and
in the possible exceptional zero, given a polynomial gap of size `d / q`. Take `a = 0`
and `β = d = 1/2` to use the estimate with no exceptional term. -/
theorem exists_perron_errors_le_mul_sub_mul_rpow_div {d : ℝ} (hd : 0 < d) :
    ∃ C > 0, ∀ {q : ℕ} {x β a : ℝ}, 1 ≤ q → exp 16 ≤ x → (q : ℝ) ^ (16 : ℕ) ≤ x →
      1 / 2 ≤ β → d / (q : ℝ) ≤ 1 - β → a ≤ 1 →
      let T := (q : ℝ) ^ 2 * exp (√(log x))
      x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3 +
          √x * log x * log (q * (T + 2)) ^ 2 + log q * log x ≤
        C * exp (-√(log x) / 2) * ((x - a * (x ^ β / β)) / (q.totient : ℝ)) := by
  let K : ℝ := 32 * ((6 : ℕ).factorial / (1 / 2 : ℝ) ^ 6)
  let D := min 1 d
  have hD : 0 < D := lt_min one_pos hd
  refine ⟨4 * K / D, by positivity, ?_⟩
  intro q x β a hq hx hqx hβ hgap ha
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans_le hq₁
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast q.totient_le
  have hx₀ := (exp_pos _).trans_le hx
  have hL : 16 ≤ log x := (le_log_iff_exp_le hx₀).2 hx
  have hβ₀ : 0 < β := by linarith
  have hβ₁ : β ≤ 1 := by linarith [div_pos hd hq₀]
  have hcut : exp (2 / β) ≤ x := by
    refine (exp_le_exp.mpr ((div_le_iff₀ hβ₀).2 ?_)).trans hx
    linarith
  have hDq : D / (q : ℝ) ≤ min 1 ((1 - β) * log x) := by
    refine le_min ((div_le_one hq₀).mpr ((min_le_left ..).trans hq₁)) ?_
    exact (div_le_div_of_nonneg_right (min_le_right ..) hq₀.le).trans
      (hgap.trans (le_mul_of_one_le_right (by linarith) (by linarith)))
  have hmodel := mul_min_one_le_sub_mul_rpow_div hβ₀ hβ₁ hcut ha
  have hmain : (x / (q : ℝ) ^ 2) * (D / 4) ≤ (x - a * (x ^ β / β)) / (q.totient : ℝ) := by
    calc
      _ = (x * (D / (q : ℝ) / 4)) / q := by ring
      _ ≤ (x - a * (x ^ β / β)) / q := div_le_div_of_nonneg_right
        ((by gcongr : x * (D / (q : ℝ) / 4) ≤ x * (min 1 ((1 - β) * log x) / 4)).trans hmodel)
        hq₀.le
      _ ≤ _ := div_le_div_of_nonneg_left
        ((by positivity : 0 ≤ x * (min 1 ((1 - β) * log x) / 4)).trans hmodel) hφ hφq
  have hT := (sq_mul_exp_sqrt_log_mem_Icc hq₁ hx hqx).2
  refine (perron_errors_le_mul_exp_neg_sqrt_log hq₁ hT).trans ?_
  calc
    _ = (4 * K / D) * exp (-√(log x) / 2) * ((x / (q : ℝ) ^ 2) * (D / 4)) := by
      field_simp
      ring
    _ ≤ _ := by gcongr

end TauCeti
