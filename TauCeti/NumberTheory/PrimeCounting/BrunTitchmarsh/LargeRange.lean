/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# The numerical inequality closing the Brun–Titchmarsh inequality for `y / k ≥ 2·10⁴`

Montgomery and Vaughan's proof of the Brun–Titchmarsh inequality with constant `2` bounds the
number of primes `p ≡ l (mod k)` in `(x, x + y]` by `(k / φ(k)) (1 / L + π(Q))`, where `L` is the
weighted diagonal sum `∑_{q ≤ Q} μ²(q) / (φ(q) (N + (3/2) q Q))`, `N = ⌊y / k⌋ + 1` and `Q ≥ 2` is
free. Partial summation against the bound `∑_{q ≤ u} μ²(q) / φ(q) ≥ log u + 1.07` for `u ≥ 6`
gives, with `u = 9Q / N`,

`(log 6 + 1.07) / (1 + u) + log (1 + u) + log (Q / 12) ≤ N L`

whenever `6 ≤ Q` and `3 Q² ≤ 2 N`. This file proves the inequality that then remains for
`y / k ≥ 2·10⁴`: if `N ≥ 20001` and `Q = ⌊√(2N / 3)⌋`, then `N` divided by the left side above,
plus `π(Q)`, is at most `2(N - 1) / log (N - 1)`. Since `t ↦ 2t / log t` increases for `t ≥ e`,
the right side is at most `2t / log t` for every `t ∈ [N - 1, N)`, that is, for every `t = y / k`
with `⌊t⌋ + 1 = N`.

The left side above is at least `(log N) / 2 + 0.06`, from `1 / (1 + u) ≥ 1 - u`,
`log (1 + u) ≥ u / (1 + u)`, `u ≤ 0.052` and `2 log (Q + 1) > log (2N / 3)`. Elementary counting
modulo `6` gives `π(Q) ≤ Q / 3 + 3`. The inequality is then
`(Q / 3 + 3) ℓ (ℓ + 0.12) + 2 (ℓ + 0.12) ≤ 0.24 N` with `ℓ = log N`, and the tangent bound
`log r ≤ r - 1` at `r = √((Q + 1) / 116)` gives `ℓ < 6.12 + 4 r`, which makes both sides
comparable to `r⁴`.

## Main results

* `TauCeti.div_add_primeCounting_le_two_mul_div_log`: the closing inequality.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134,
  Theorem 2 and Lemma 7.
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc. **84**
  (1978), 547–567, §8.
-/

public section

open Real
open scoped Nat

namespace TauCeti

/-- The quantity `(log 6 + 1.07) / (1 + u) + log (1 + u) + log (q / 12)` with `u = 9q / n` is at
least `(log n) / 2 + 0.06` when `n ≥ 20001` and `3q² ≤ 2n < 3(q + 1)²`. -/
private theorem log_div_two_add_le {n q : ℝ} (hn : 20001 ≤ n) (hq : 115 ≤ q)
    (h₁ : 3 * q ^ 2 ≤ 2 * n) (h₂ : 2 * n < 3 * (q + 1) ^ 2) :
    log n / 2 + 0.06 ≤
      (log 6 + 1.07) / (1 + 9 * q / n) + log (1 + 9 * q / n) + log (q / 12) := by
  have hn0 : 0 < n := by linarith
  have hq0 : 0 < q := by linarith
  set u := 9 * q / n with hu_def
  have hu0 : 0 ≤ u := by positivity
  have hun : u * n = 9 * q := by rw [hu_def]; field_simp
  -- `u² n² = 81 q² ≤ 54 n`, so `u² ≤ 54 / n ≤ 54 / 20001` and `u ≤ 0.052`.
  have hu2 : u ^ 2 * n ≤ 54 := by
    have h : u ^ 2 * n * n ≤ 54 * n := by
      rw [show u ^ 2 * n * n = (u * n) ^ 2 by ring, hun]
      linarith
    exact le_of_mul_le_mul_right h hn0
  have hu : u ≤ 0.052 := by
    have h : u ^ 2 ≤ 0.052 ^ 2 := by
      linarith [(mul_le_mul_of_nonneg_left hn (sq_nonneg u)).trans hu2]
    exact (pow_le_pow_iff_left₀ hu0 (by norm_num) two_ne_zero).1 h
  have hl2 := log_two_lt_d9
  have hl2' := log_two_gt_d9
  have hl3 := log_three_lt_d9
  have hl3' := log_three_gt_d9
  have h6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h12 : log 12 = 2 * log 2 + log 3 := by
    rw [two_mul, ← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  -- `log (1 + u) ≥ u / (1 + u)`, and the first two terms are at least
  -- `log 6 + 1.07 - (log 6 + 0.07) u`.
  have hlog1u : 1 - (1 + u)⁻¹ ≤ log (1 + u) := one_sub_inv_le_log_of_pos (by positivity)
  have hfirst :
      log 6 + 1.07 - (log 6 + 0.07) * u ≤ (log 6 + 1.07) / (1 + u) + (1 - (1 + u)⁻¹) := by
    have h : (log 6 + 1.07) / (1 + u) + (1 - (1 + u)⁻¹) = (log 6 + 1.07 + u) / (1 + u) := by
      field_simp; ring
    rw [h, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ log 6 + 0.07 by linarith) (sq_nonneg u)]
  -- `2 log (q + 1) > log (2n / 3)` and `log (q + 1) ≤ log q + 1 / q`.
  have hq1 : log (2 * n / 3) < 2 * log (q + 1) := by
    rw [show 2 * log (q + 1) = log ((q + 1) ^ 2) by simp [log_pow]]
    exact log_lt_log (by positivity) (by linarith)
  have hq2 : log (q + 1) ≤ log q + 1 / q := by
    have h := log_le_sub_one_of_pos (x := (q + 1) / q) (by positivity)
    rw [log_div (by positivity) hq0.ne'] at h
    have : (q + 1) / q - 1 = 1 / q := by field_simp; ring
    linarith
  have hq3 : 1 / q ≤ 1 / 115 := one_div_le_one_div_of_le (by norm_num) hq
  have h2n3 : log (2 * n / 3) = log 2 + log n - log 3 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) hn0.ne']
  have hprod : (log 6 + 0.07) * u ≤ 1.87 * 0.052 :=
    mul_le_mul (by linarith) hu hu0 (by norm_num)
  rw [log_div hq0.ne' (by norm_num)]
  linarith

/-- With `r = √((q + 1) / 116)`, `log n < 6.12 + 4r` when `2n < 3(q + 1)²` and `q ≥ 115`. -/
private theorem log_lt_add_four_mul_sqrt {n q : ℝ} (hn : 0 < n) (hq : 115 ≤ q)
    (h₂ : 2 * n < 3 * (q + 1) ^ 2) : log n < 6.12 + 4 * √((q + 1) / 116) := by
  set r := √((q + 1) / 116)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (q + 1) / 116 := Real.sq_sqrt (by positivity)
  have hl2 := log_two_lt_d9
  have hl3 := log_three_lt_d9
  -- `log n < log 3 - log 2 + 2 log (q + 1)` and `log (q + 1) = log 116 + 2 log r`.
  have h₁ : log n < log 3 - log 2 + 2 * log (q + 1) := by
    have h := log_lt_log hn (show n < 3 / 2 * (q + 1) ^ 2 by linarith)
    rwa [log_mul (by norm_num) (by positivity), log_div (by norm_num) (by norm_num),
      log_pow] at h
  have hq1 : log (q + 1) = log 116 + 2 * log r := by
    rw [show 2 * log r = log (r ^ 2) by simp [log_pow], hr2,
      ← log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h116 : log 116 ≤ 7 * log 2 := by
    rw [show 7 * log 2 = log (2 ^ 7) by simp [log_pow]]
    exact log_le_log (by norm_num) (by norm_num)
  have hr := log_le_sub_one_of_pos hr0
  linarith

/-- `(q / 3 + 3) ℓ (ℓ + 0.12) + 2 (ℓ + 0.12) ≤ 0.24 n` with `ℓ = log n ≥ 0`, when `q ≥ 115` and
`3q² ≤ 2n < 3(q + 1)²`: with `r = √((q + 1) / 116) ≥ 1`, the left side is at most a polynomial in
`r` of degree `4` below `0.36 q² = 0.36 (116 r² - 1)²`. -/
private theorem add_mul_log_mul_le {n q : ℝ} (hn : 0 < n) (hq : 115 ≤ q)
    (h₁ : 3 * q ^ 2 ≤ 2 * n) (h₂ : 2 * n < 3 * (q + 1) ^ 2) (hℓ : 0 ≤ log n) :
    (q / 3 + 3) * log n * (log n + 0.12) + 2 * (log n + 0.12) ≤ 0.24 * n := by
  have hM := log_lt_add_four_mul_sqrt hn hq h₂
  set r := √((q + 1) / 116)
  have hr2 : r ^ 2 = (q + 1) / 116 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hqr : q = 116 * r ^ 2 - 1 := by rw [hr2]; ring
  have hℓℓ : log n * (log n + 0.12) ≤ (6.12 + 4 * r) * (6.24 + 4 * r) :=
    mul_le_mul hM.le (by linarith) (by linarith) (by linarith)
  have hℓ2 : log n + 0.12 ≤ 6.24 + 4 * r := by linarith
  calc (q / 3 + 3) * log n * (log n + 0.12) + 2 * (log n + 0.12)
      ≤ (q / 3 + 3) * ((6.12 + 4 * r) * (6.24 + 4 * r)) + 2 * (6.24 + 4 * r) := by
        rw [mul_assoc]
        gcongr
    _ ≤ 0.36 * q ^ 2 := by
        rw [hqr]; nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr1)]
    _ ≤ 0.24 * n := by linarith

/-- **The closing inequality of the Brun–Titchmarsh inequality for `y / k ≥ 2·10⁴`.** If
`N ≥ 20001` and `3Q² ≤ 2N < 3(Q + 1)²`, that is, `Q = ⌊√(2N / 3)⌋`, then with `u = 9Q / N`,

`N / ((log 6 + 1.07) / (1 + u) + log (1 + u) + log (Q / 12)) + π(Q) ≤ 2(N - 1) / log (N - 1)`.

In Montgomery and Vaughan's proof the denominator is a lower bound for `N L`, where `L` is the
weighted diagonal sum for `N` consecutive integers and moduli up to `Q`; for such `L` the
inequality gives `1 / L + π(Q) ≤ 2(N - 1) / log (N - 1)`. -/
theorem div_add_primeCounting_le_two_mul_div_log {N Q : ℕ} (hN : 20001 ≤ N)
    (h₁ : 3 * Q ^ 2 ≤ 2 * N) (h₂ : 2 * N < 3 * (Q + 1) ^ 2) :
    (N : ℝ) / ((log 6 + 1.07) / (1 + 9 * Q / N) + log (1 + 9 * Q / N) + log (Q / 12)) +
        Nat.primeCounting Q ≤ 2 * (N - 1) / log (N - 1) := by
  have hQ : 115 ≤ Q := by
    by_contra! hQ
    have := Nat.pow_le_pow_left (show Q + 1 ≤ 115 by omega) 2
    omega
  have hn : (20001 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : (115 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h₁' : 3 * (Q : ℝ) ^ 2 ≤ 2 * N := by exact_mod_cast h₁
  have h₂' : 2 * (N : ℝ) < 3 * (Q + 1) ^ 2 := by exact_mod_cast h₂
  have hn0 : (0 : ℝ) < N := by linarith
  -- `π(Q) ≤ Q / 3 + 3`, counting the integers prime to `6`.
  have hπ : (Nat.primeCounting Q : ℝ) ≤ Q / 3 + 3 := by
    have h := Nat.primeCounting_add_le (a := 6) (k := 6) (by norm_num) le_rfl (Q - 6)
    rw [show 6 + (Q - 6) = Q by omega, show Nat.primeCounting 6 = 3 by decide,
      show φ 6 = 2 by decide] at h
    have h3 : 3 * Nat.primeCounting Q ≤ Q + 9 := by omega
    have h3' : 3 * (Nat.primeCounting Q : ℝ) ≤ Q + 9 := by exact_mod_cast h3
    linarith
  set ℓ := log N
  have hA := log_div_two_add_le hn hq h₁' h₂'
  -- `ℓ ≥ log 2¹⁴ > 9.7`.
  have hℓ : 9.7 ≤ ℓ := by
    have h := log_le_log (by norm_num) (show ((2 : ℝ) ^ 14) ≤ N by linarith)
    rw [log_pow] at h
    have := log_two_gt_d9
    push_cast at h
    linarith
  have hA0 : 0 < ℓ / 2 + 0.06 := by linarith
  -- `log (N - 1) ≤ ℓ`, so the right side is at least `2 (N - 1) / ℓ`.
  have hR : 2 * ((N : ℝ) - 1) / ℓ ≤ 2 * (N - 1) / log (N - 1) := by
    have hlog : 0 < log ((N : ℝ) - 1) := log_pos (by linarith)
    exact div_le_div_of_nonneg_left (by linarith) hlog (log_le_log (by linarith) (by linarith))
  have hkey := add_mul_log_mul_le hn0 hq h₁' h₂' (by linarith)
  calc _ ≤ N / (ℓ / 2 + 0.06) + (Q / 3 + 3) := by
        gcongr
    _ ≤ 2 * ((N : ℝ) - 1) / ℓ := by
        rw [div_add' _ _ _ hA0.ne', div_le_div_iff₀ hA0 (by linarith)]
        -- This is `hkey` halved, after expanding both sides.
        linarith
    _ ≤ 2 * (N - 1) / log (N - 1) := hR

end TauCeti
