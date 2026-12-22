/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import TauCeti.NumberTheory.Chebyshev.PsiSubTheta

/-!
# Prime powers do not erase the character-sum margin

Put `ε = 0.002811`. For real `k ≥ 2 · 10 ^ 10` the von Mangoldt mass

`M = (ψ(k) - θ(k)) - (ψ(k / 2) - θ(k / 2))`

of the proper prime powers in `(k / 2, k]` is smaller than `((1 - 3 ε) / 8 - 0.1239) k`.
Consequently, for coefficients `b` of norm at most `1` at these prime powers, a lower bound
`‖P‖ ≥ (1 - 3 ε) k / 8` for the sum `P = ∑_{k / 2 < p ≤ k} (log p) b(p)` over primes gives the
lower bound `‖V‖ > 0.1239 k` for the sum `V = ∑_{k / 2 < n ≤ k} Λ(n) b(n)` over all integers:
`‖V - P‖ ≤ M` by `Chebyshev.norm_sum_Ioc_vonMangoldt_smul_sub_le`, and `M` is bounded through the
explicit estimate `ψ(k) - θ(k) < (367 / 8000000) k`, in which `367 / 8000000` is the margin
`(1 - 3 ε) / 8 - 0.1239`.

This is the step of Bennett and Siksek's argument that passes from a character sum over primes,
weighted by `log p`, to the same sum weighted by the von Mangoldt function.

## Main results

* `Chebyshev.psi_sub_theta_lt_mul_of_two_mul_ten_pow_le`: for `k ≥ 2 · 10 ^ 10`,
  `ψ(k) - θ(k) < (367 / 8000000) k`.
* `Chebyshev.psi_sub_theta_sub_psi_sub_theta_half_lt`: the bound for `M`.
* `Chebyshev.lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime`: the implication
  `‖P‖ ≥ (1 - 3 ε) k / 8 → ‖V‖ > 0.1239 k`, for coefficients in a real normed space.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, §6, end of Case I, pp. 369–370.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- For `k ≥ 2 · 10 ^ 10`, `(log k / log 2) k ^ (1 / 3) ≤ 35 k / 7290000`. -/
private theorem log_div_log_two_mul_rpow_le {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    log k / log 2 * k ^ ((1 : ℝ) / 3) ≤ 35 * (k / 7290000) := by
  -- The quotient `log k / k ^ (2 / 3)` decreases beyond `exp (3 / 2)`, and at `k₀ = 2 · 10 ^ 10`
  -- one has `log k₀ ≤ 35 log 2` and `k₀ ^ (2 / 3) ≥ 2700 ^ 2 = 7290000`.
  have hk₀ : (0 : ℝ) < 2 * 10 ^ 10 := by positivity
  have hk0 : 0 < k := hk₀.trans_le hk
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlogk₀ : log (2 * 10 ^ 10) ≤ 35 * log 2 := by
    have h := log_le_log hk₀ (by norm_num : (2 : ℝ) * 10 ^ 10 ≤ 2 ^ 35)
    rwa [log_pow, Nat.cast_ofNat] at h
  have hexp : exp ((2 : ℝ) / 3)⁻¹ ≤ 2 * 10 ^ 10 :=
    calc exp ((2 : ℝ) / 3)⁻¹ ≤ exp (1 + 1) := exp_le_exp.2 (by norm_num)
      _ = exp 1 * exp 1 := exp_add 1 1
      _ ≤ 3 * 3 := by nlinarith [exp_one_lt_three, exp_pos 1]
      _ ≤ 2 * 10 ^ 10 := by norm_num
  have h2700 : ((2700 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = 2700 ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast]
    norm_num
  have hk₀23 : (7290000 : ℝ) ≤ (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
    calc (7290000 : ℝ) = 2700 ^ 2 := by norm_num
      _ = ((2700 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) := h2700.symm
      _ ≤ (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
          rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have hanti : log k / k ^ ((2 : ℝ) / 3) ≤ log (2 * 10 ^ 10) / (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) :=
    log_div_self_rpow_antitoneOn (by norm_num) (Set.mem_Ici.2 hexp)
      (Set.mem_Ici.2 (hexp.trans hk)) hk
  have hk13 : k ^ ((1 : ℝ) / 3) = k / k ^ ((2 : ℝ) / 3) := by
    rw [eq_div_iff (rpow_pos_of_pos hk0 _).ne', ← rpow_add hk0]
    norm_num
  have h2 : log k / log 2 * k ^ ((1 : ℝ) / 3) = log k / k ^ ((2 : ℝ) / 3) * k / log 2 := by
    rw [hk13]
    ring
  rw [h2, div_le_iff₀ hl2]
  calc log k / k ^ ((2 : ℝ) / 3) * k
      ≤ log (2 * 10 ^ 10) / (2 * 10 ^ 10) ^ ((2 : ℝ) / 3) * k :=
        mul_le_mul_of_nonneg_right hanti hk0.le
    _ ≤ 35 * log 2 / 7290000 * k :=
        mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hlogk₀ (by norm_num) hk₀23)
          hk0.le
    _ = 35 * (k / 7290000) * log 2 := by ring

/-- **An explicit bound for the prime-power mass.** For `k ≥ 2 · 10 ^ 10`,
`ψ(k) - θ(k) < (367 / 8000000) k`. -/
theorem psi_sub_theta_lt_mul_of_two_mul_ten_pow_le {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    ψ k - θ k < 367 / 8000000 * k := by
  -- From `θ(t) ≤ 2 t`, `ψ(k) - θ(k) ≤ 2 (√k + (log k / log 2) k ^ (1 / 3))`, and beyond
  -- `2 · 10 ^ 10` this is at most `2 (1 / 140000 + 35 / 7290000) k`.
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have hlog4 : log 4 ≤ 2 := by
    rw [h42, log_pow, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hθ : ∀ y : ℝ, 2 ≤ y → θ y ≤ 2 * y := fun y hy ↦
    (theta_le_log4_mul_x (by linarith)).trans (mul_le_mul_of_nonneg_right hlog4 (by linarith))
  have hs : (140000 : ℝ) ≤ √k := (le_sqrt' (by norm_num)).2 (by linarith)
  have hsqrt : √k ≤ k / 140000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_self_sqrt hk0.le, sqrt_nonneg k]
  have hmax : max (log k / log 2 - 2) 0 ≤ log k / log 2 :=
    max_le (by linarith) (div_nonneg (log_nonneg (by linarith)) hl2.le)
  have h3 : 0 ≤ k ^ ((1 : ℝ) / 3) := rpow_nonneg hk0.le _
  calc ψ k - θ k ≤ 2 * (√k + max (log k / log 2 - 2) 0 * k ^ ((1 : ℝ) / 3)) :=
        psi_sub_theta_le_of_theta_le hk0.le hθ
    _ ≤ 2 * (k / 140000 + 35 * (k / 7290000)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqrt
          ((mul_le_mul_of_nonneg_right hmax h3).trans (log_div_log_two_mul_rpow_le hk)))
          zero_le_two
    _ < 367 / 8000000 * k := by linarith

/-- **The prime-power mass of `(k / 2, k]`** (Bennett and Siksek, §6, end of Case I,
pp. 369–370). For `k ≥ 2 · 10 ^ 10`, the von Mangoldt mass
`M = (ψ(k) - θ(k)) - (ψ(k / 2) - θ(k / 2))` of the proper prime powers in `(k / 2, k]` is less than
`((1 - 3 ε) / 8 - 0.1239) k` with `ε = 0.002811`; the constant is `367 / 8000000`. -/
theorem psi_sub_theta_sub_psi_sub_theta_half_lt {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) :
    ψ k - θ k - (ψ (k / 2) - θ (k / 2)) < ((1 - 3 * 0.002811) / 8 - 0.1239) * k := by
  have h := psi_sub_theta_lt_mul_of_two_mul_ten_pow_le hk
  have hc : ((1 - 3 * 0.002811) / 8 - 0.1239 : ℝ) = 367 / 8000000 := by norm_num
  rw [hc]
  linarith [theta_le_psi (k / 2)]

/-- **Prime powers do not erase the character-sum margin** (Bennett and Siksek, §6, end of Case I,
pp. 369–370). Let `k ≥ 2 · 10 ^ 10` and let `b` have norm at most `1` at the proper prime powers
`k / 2 < n ≤ k`. If the sum `P` of `(log p) b(p)` over the primes `k / 2 < p ≤ k` has
`‖P‖ ≥ (1 - 3 ε) k / 8` with `ε = 0.002811`, then the sum `V` of `Λ(n) b(n)` over the integers
`k / 2 < n ≤ k` has `‖V‖ > 0.1239 k`. -/
theorem lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {b : ℕ → E} {k : ℝ}
    (hk : 2 * 10 ^ 10 ≤ k)
    (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ¬n.Prime → IsPrimePow n → ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n‖ := by
  have hk0 : (0 : ℝ) ≤ k := le_trans (by positivity) hk
  have h1 := norm_sum_Ioc_vonMangoldt_smul_sub_le (half_le_self hk0) hb
  have h2 := psi_sub_theta_sub_psi_sub_theta_half_lt hk
  have h3 := norm_sub_norm_le
    (∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, log p • b p)
    (∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, Λ n • b n)
  rw [norm_sub_rev] at h3
  linarith

/-- The margin statement for complex coefficients of modulus at most `1` on all of `(k / 2, k]`,
with the weights written as products. -/
example {b : ℕ → ℂ} {k : ℝ} (hk : 2 * 10 ^ 10 ≤ k) (hb : ∀ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, ‖b n‖ ≤ 1)
    (hP : (1 - 3 * 0.002811) * k / 8 ≤
      ‖∑ p ∈ (Ioc ⌊k / 2⌋₊ ⌊k⌋₊).filter Nat.Prime, b p * (log p : ℂ)‖) :
    0.1239 * k < ‖∑ n ∈ Ioc ⌊k / 2⌋₊ ⌊k⌋₊, b n * (Λ n : ℂ)‖ := by
  have h := lt_norm_sum_Ioc_vonMangoldt_smul_of_le_norm_sum_filter_prime hk
    (fun n hn _ _ ↦ hb n hn)
    (by simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using hP)
  simpa only [Complex.real_smul, mul_comm (Complex.ofReal _)] using h

end Chebyshev
