/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Primes between consecutive powers from a backwards prime interval

Dudek's backwards interval with coefficient `4 / π` implies that for every real
`x ≥ 1` the interval `(x, x + 3 x^(2/3)]` contains a prime. This needs no hypothesis
on a table of prime gaps. A chain of nineteen primes covers the small range.
For the rest, setting `x = t^6` makes the desired width `3 t^4`. At the right
endpoint, bound the square root by `1.1 t^3` and its logarithm by `2.13 t`.

In particular there is a prime strictly between `x^k` and `(x+1)^k` for every
real `x ≥ 1` and every real `k ≥ 3`, including consecutive integer cubes.

## References

* A. W. Dudek, *On the Riemann Hypothesis and the Difference Between Primes*,
  arXiv:1402.6417v2, Theorem 2 (input).
-/

open Real

namespace TauCeti

private def PrimeCover (a b : ℕ) : Prop :=
  ∀ x : ℝ, a ≤ x → x < b → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 3 * x ^ (2 / 3 : ℝ)

private theorem PrimeCover.join {a b c : ℕ} (hab : PrimeCover a b) (hbc : PrimeCover b c) :
    PrimeCover a c := by
  intro x hax hxc
  rcases lt_or_ge x (b : ℝ) with h | h
  · exact hab x hax h
  · exact hbc x h hxc

private theorem primeCover_step (a p : ℕ) (h : (p - a) ^ 3 ≤ 27 * a ^ 2) (hp : p.Prime) :
    PrimeCover a p := by
  intro x hax hxp
  refine ⟨p, hp, hxp, ?_⟩
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans hax
  have hap : a ≤ p := Nat.cast_le (α := ℝ) |>.mp (hax.trans hxp.le)
  have ht : (((p - a : ℕ) : ℝ) ^ 3) ≤ (27 : ℝ) * (a : ℝ) ^ 2 := by exact_mod_cast h
  rw [Nat.cast_sub hap] at ht
  have hw : (p : ℝ) - a ≤ 3 * x ^ (2 / 3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (sub_nonneg.mpr (hax.trans hxp.le)) (by positivity)
      (by decide : 3 ≠ 0)).mp
    rw [mul_pow, ← rpow_mul_natCast hx, show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num,
      rpow_natCast]
    refine ht.trans ?_
    norm_num
    gcongr
  linarith

private theorem primeCover_small : PrimeCover 1 4283 := by
  refine (primeCover_step 1 3 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 3 7 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 7 17 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 17 31 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 31 59 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 59 103 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 103 167 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 167 257 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 257 373 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 373 523 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 523 709 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 709 947 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 947 1231 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 1231 1571 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 1571 1973 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 1973 2441 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 2441 2971 (by decide) (by norm_num)).join ?_
  refine (primeCover_step 2971 3583 (by decide) (by norm_num)).join ?_
  exact primeCover_step 3583 4283 (by decide) (by norm_num)

private theorem log_sixth_add_le {t : ℝ} (ht : 4 ≤ t) :
    log (t ^ 6 + 3 * t ^ 4) ≤ 213 / 100 * t := by
  have hp : 0 < t := by linarith
  have hy : t ^ 6 + 3 * t ^ 4 ≤ 19 / 16 * t ^ 6 := by
    nlinarith only [mul_nonneg (show 0 ≤ t ^ 2 - 16 by nlinarith) (pow_nonneg hp.le 4)]
  have hl := log_le_log (by positivity) hy
  rw [log_mul (by norm_num) (by positivity), log_pow] at hl
  have h := log_le_sub_one_of_pos (show 0 < t / 4 by positivity)
  rw [log_div hp.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
  push_cast at hl h
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 19 / 16 by norm_num), log_two_lt_d9]

private theorem dudek_width_le {t : ℝ} (ht : 4 ≤ t) :
    4 / π * √(t ^ 6 + 3 * t ^ 4) * log (t ^ 6 + 3 * t ^ 4) ≤ 3 * t ^ 4 := by
  have hp : 0 < t := by linarith
  have hs : √(t ^ 6 + 3 * t ^ 4) ≤ 11 / 10 * t ^ 3 := by
    apply (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith only [mul_nonneg (show 0 ≤ 21 * t ^ 2 - 300 by nlinarith) (pow_nonneg hp.le 4)]
  calc
    _ ≤ 4 / π * (11 / 10 * t ^ 3) * (213 / 100 * t) :=
      (mul_le_mul_of_nonneg_left (log_sixth_add_le ht) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))
    _ = (4 * (11 / 10) * (213 / 100) / π) * t ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2]))
      (by positivity)

public section

/-- Dudek's backwards interval gives this forward interval all the way down to one. -/
theorem exists_prime_le_add_three_mul_rpow_of_dudek
    (h : ∀ {y : ℝ}, 2 ≤ y → ∃ p : ℕ, p.Prime ∧ y - 4 / π * √y * log y < p ∧ (p : ℝ) ≤ y)
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 3 * x ^ (2 / 3 : ℝ) := by
  rcases lt_or_ge x 4096 with hs | hs
  · exact primeCover_small x (by simpa) (by norm_num; linarith)
  have hx₀ : 0 < x := by linarith
  let t := x ^ (1 / 6 : ℝ)
  have ht : t ^ 6 = x := by
    rw [← rpow_mul_natCast hx₀.le, show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, rpow_one]
  have ht' : t ^ 4 = x ^ (2 / 3 : ℝ) := by
    rw [← rpow_mul_natCast hx₀.le, show (1 / 6 : ℝ) * (4 : ℕ) = 2 / 3 by norm_num]
  have ht₄ : 4 ≤ t := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by unfold t; positivity)
      (by decide : 6 ≠ 0)).mp
    rw [ht]
    norm_num
    exact hs
  rw [← ht', ← ht]
  obtain ⟨p, hp, hl, hu⟩ := h (show 2 ≤ t ^ 6 + 3 * t ^ 4 by
    linarith [show 0 ≤ t ^ 4 by positivity])
  exact ⟨p, hp, by linarith [dudek_width_le ht₄], hu⟩

/-- Increasing the coefficient and the exponent preserves the interval result. -/
theorem exists_prime_le_add_mul_rpow_of_dudek
    (h : ∀ {y : ℝ}, 2 ≤ y → ∃ p : ℕ, p.Prime ∧ y - 4 / π * √y * log y < p ∧ (p : ℝ) ≤ y)
    {x c θ : ℝ} (hx : 1 ≤ x) (hc : 3 ≤ c) (hθ : 2 / 3 ≤ θ) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + c * x ^ θ := by
  obtain ⟨p, hp, h₁, h₂⟩ := exists_prime_le_add_three_mul_rpow_of_dudek h hx
  exact ⟨p, hp, h₁, h₂.trans (add_le_add_right
    (mul_le_mul hc (rpow_le_rpow_of_exponent_le hx hθ) (by positivity) (by linarith)) _)⟩

/-- For real powers the tangent inequality is strict, keeping the right endpoint open. -/
theorem add_mul_rpow_sub_one_lt_rpow_add_one {x k : ℝ} (hx : 0 < x) (hk : 1 < k) :
    x ^ k + k * x ^ (k - 1) < (x + 1) ^ k := by
  have h := one_add_mul_self_lt_rpow_one_add (s := x⁻¹) (by linarith [inv_pos.mpr hx])
    (by positivity) hk
  calc
    _ = x ^ k * (1 + k * x⁻¹) := by rw [rpow_sub_one hx.ne']; ring
    _ < x ^ k * (1 + x⁻¹) ^ k := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [← mul_rpow hx.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ hx.ne']

/-- **Primes between consecutive real powers.** Dudek's backwards interval alone
suffices, with no finite prime-gap assumption and no integrality restriction on `x` or `k`. -/
theorem exists_prime_between_rpow_of_dudek
    (h : ∀ {y : ℝ}, 2 ≤ y → ∃ p : ℕ, p.Prime ∧ y - 4 / π * √y * log y < p ∧ (p : ℝ) ≤ y)
    {x k : ℝ} (hx : 1 ≤ x) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ x ^ k < p ∧ (p : ℝ) < (x + 1) ^ k := by
  have hp : 0 < x := by linarith
  have hk' : 0 < k := by linarith
  have he : 2 / 3 ≤ (k - 1) / k := (le_div_iff₀ hk').mpr (by linarith)
  obtain ⟨p, hpr, hl, hu⟩ := exists_prime_le_add_mul_rpow_of_dudek h
    (one_le_rpow hx hk'.le) hk he
  rw [← rpow_mul hp.le, mul_div_cancel₀ _ hk'.ne'] at hu
  exact ⟨p, hpr, hl, hu.trans_lt (add_mul_rpow_sub_one_lt_rpow_add_one hp (by linarith))⟩

/-- In particular, every pair of consecutive integer `k`-th powers starting at one
strictly brackets a prime for each `k ≥ 3`. -/
theorem exists_prime_between_pow_of_dudek
    (h : ∀ {y : ℝ}, 2 ≤ y → ∃ p : ℕ, p.Prime ∧ y - 4 / π * √y * log y < p ∧ (p : ℝ) ≤ y)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ n ^ k < p ∧ p < (n + 1) ^ k := by
  obtain ⟨p, hp, hl, hu⟩ := exists_prime_between_rpow_of_dudek h
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn) (show 3 ≤ (k : ℝ) by exact_mod_cast hk)
  rw [rpow_natCast] at hl hu
  exact ⟨p, hp, by exact_mod_cast hl, by exact_mod_cast hu⟩

end

end TauCeti
