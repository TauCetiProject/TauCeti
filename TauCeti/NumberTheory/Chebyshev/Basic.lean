/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.LcmUpto

/-!
# Basic helpers for Chebyshev's `θ` and `ψ`

This file records elementary consequences of linear upper bounds `θ y ≤ c * y` and
`ψ y ≤ c * y` on `[2, ∞)` for Mathlib's Chebyshev functions `Chebyshev.theta` and `Chebyshev.psi`.
Since `0 < θ 2 ≤ ψ 2`, any such bound forces `0 < c`, and since both `θ` and `ψ` vanish below
`2`, the linear bound extends automatically from `[2, ∞)` to `[0, ∞)`.

The two summatory functions `∑_{n ≤ x} Λ(n) log n` and `∑_{n ≤ x} (Λ * Λ)(n)` are written
through `ψ`: the first by Abel summation, the second by Dirichlet's hyperbola method split at `√x`.
Together they reduce Selberg's sum `∑_{n ≤ x} ((Λ * Λ)(n) - Λ(n) log n)` to values of `ψ`.

It also records the differences `ψ(x) - ψ(y)` and `θ(x) - θ(y)` for `y ≤ x` as sums over the
integers, respectively the primes, of the interval `(y, x]`. Bounding each `log p` by `log B` for
`x ≤ B` bounds `θ(x) - θ(y)` by `log B` times the number of primes in `(y, x]`, and for `1 < B`
this becomes a lower bound for that number of primes.

## Main results

* `Chebyshev.pos_of_theta_le`, `Chebyshev.pos_of_psi_le`: positivity of `c` from a linear upper
  bound on `θ` or `ψ` on `[2, ∞)`.
* `Chebyshev.theta_le_mul_of_nonneg`, `Chebyshev.psi_le_mul_of_nonneg`: extension of a linear upper
  bound on `θ` or `ψ` from `[2, ∞)` to `[0, ∞)`.
* `Chebyshev.psi_sub_psi_eq_sum_Ioc`, `Chebyshev.theta_sub_theta_eq_sum_Ioc`: for `y ≤ x`, the
  differences `ψ(x) - ψ(y)` and `θ(x) - θ(y)` as sums over the integers and primes of `(y, x]`.
* `Chebyshev.theta_sub_theta_le_card_mul_log`, `Chebyshev.theta_sub_theta_div_log_le_card`: for
  `x ≤ B`, `θ(x) - θ(y)` is at most `log B` times the number of primes `y < p ≤ x`, since each
  such prime contributes `log p ≤ log B`; hence for `x ≤ B` and `1 < B` that number of primes is
  at least `(θ(x) - θ(y)) / log B`.
* `Chebyshev.theta_eq_sum_Ioc_ite`: `θ(x)` as a sum over all positive integers `n ≤ x` of the
  prime indicator times `log n`.
* `Chebyshev.theta_ten`: `θ(10) = log 210`, and `Chebyshev.psi_three`: `ψ(3) = log 2 + log 3`.
* `Chebyshev.psi_le_mul_log_four`: the unconditional bound `ψ x ≤ x log 4` for `x ≥ 0`. It
  follows Mathlib's `Chebyshev.theta_le_log4_mul_x`, with `Nat.lcmUpto_le_four_pow` in place of
  `primorial_le_four_pow`.
* `Chebyshev.sum_vonMangoldt_mul_log_eq_psi_mul_log_sub_integral`: Abel summation,
  `∑_{n ≤ x} Λ(n) log n = ψ(x) log x - ∫_1^x ψ(t) dt / t`.
* `Chebyshev.sum_vonMangoldt_mul_vonMangoldt_eq_two_mul_sum_sub_sq`: Dirichlet's hyperbola method
  for `Λ * Λ`, `∑_{n ≤ x} (Λ * Λ)(n) = 2 ∑_{a ≤ √x} Λ(a) ψ(x / a) - ψ(√x)²`.
* `Chebyshev.psi_natCast_eq_sum_Icc`: `ψ(N) = ∑_{n=1}^N Λ(n)` for natural `N`, and
  `Chebyshev.sum_Icc_vonMangoldt_sq_le`: the second moment `∑_{n=1}^N Λ(n)² ≤ ψ(N) log N`.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- Any linear upper bound `θ y ≤ c * y` on `[2, ∞)` forces `0 < c`. -/
theorem pos_of_theta_le {c : ℝ} (hθ : ∀ y, 2 ≤ y → θ y ≤ c * y) : 0 < c :=
  pos_of_mul_pos_left ((theta_pos le_rfl).trans_le (hθ 2 le_rfl)) zero_le_two

/-- Any linear upper bound `ψ y ≤ c * y` on `[2, ∞)` forces `0 < c`. -/
theorem pos_of_psi_le {c : ℝ} (hψ : ∀ y, 2 ≤ y → ψ y ≤ c * y) : 0 < c :=
  pos_of_theta_le fun y hy ↦ (theta_le_psi y).trans (hψ y hy)

/-- Extending a linear upper bound `θ t ≤ c * t` from `[2, ∞)` to `[0, ∞)`. -/
theorem theta_le_mul_of_nonneg {c y : ℝ} (hy : 0 ≤ y)
    (hθ : ∀ t, 2 ≤ t → θ t ≤ c * t) : θ y ≤ c * y := by
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [theta_eq_zero_of_lt_two hy2]
    exact mul_nonneg (pos_of_theta_le hθ).le hy
  · exact hθ y hy2

/-- Extending a linear upper bound `ψ t ≤ c * t` from `[2, ∞)` to `[0, ∞)`. -/
theorem psi_le_mul_of_nonneg {c y : ℝ} (hy : 0 ≤ y) (hψ : ∀ t, 2 ≤ t → ψ t ≤ c * t) :
    ψ y ≤ c * y := by
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [psi_eq_zero_of_lt_two hy2]
    exact mul_nonneg (pos_of_psi_le hψ).le hy
  · exact hψ y hy2

/-- At a natural cutoff, `ψ(N)` is the sum of `Λ(n)` over `1 ≤ n ≤ N`. -/
theorem psi_natCast_eq_sum_Icc (N : ℕ) : ψ N = ∑ n ∈ Icc 1 N, Λ n := by
  rw [psi, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add]

/-- The second moment of the von Mangoldt function: `∑_{n=1}^N Λ(n)² ≤ ψ(N) log N`, since
`Λ(n) ≤ log n ≤ log N` for `n ≤ N`. -/
theorem sum_Icc_vonMangoldt_sq_le (N : ℕ) : ∑ n ∈ Icc 1 N, Λ n ^ 2 ≤ ψ N * log N := by
  rw [psi_natCast_eq_sum_Icc, sum_mul]
  gcongr with n hn
  rw [sq]
  gcongr
  have hn := mem_Icc.1 hn
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))

/-! ### Differences over an interval -/

/-- For `y ≤ x`, `ψ(x) - ψ(y)` is the sum of `Λ(n)` over the integers `y < n ≤ x`. -/
theorem psi_sub_psi_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    ψ x - ψ y = ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, Λ n := by
  rw [psi, psi, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- `θ(x)` as a sum over the positive integers `n ≤ x` of `log n` on primes and `0` elsewhere. -/
theorem theta_eq_sum_Ioc_ite (x : ℝ) :
    θ x = ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime then log n else 0 := by
  rw [theta, sum_filter]

/-- For `y ≤ x`, `θ(x) - θ(y)` is the sum of `log p` over the primes `y < p ≤ x`. -/
theorem theta_sub_theta_eq_sum_Ioc {y x : ℝ} (hyx : y ≤ x) :
    θ x - θ y = ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, log p := by
  rw [theta, theta, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono hyx), add_sub_cancel_left]

/-- If `x ≤ B`, then `θ(x) - θ(y)` is at most `log B` times the number of primes `y < p ≤ x`. -/
theorem theta_sub_theta_le_card_mul_log {y x B : ℝ} (hxB : x ≤ B) :
    θ x - θ y ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) * log B := by
  rcases le_total y x with hyx | hxy
  · rw [theta_sub_theta_eq_sum_Ioc hyx, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
    obtain ⟨hp, hpp⟩ := mem_filter.mp hp
    exact log_le_log (mod_cast hpp.pos)
      (((Nat.le_floor_iff' hpp.ne_zero).mp (mem_Ioc.mp hp).2).trans hxB)
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono hxy), filter_empty, card_empty, Nat.cast_zero,
      zero_mul, sub_nonpos]
    exact theta_mono hxy

/-- For `x ≤ B` and `1 < B`, the number of primes `y < p ≤ x` is at least
`(θ(x) - θ(y)) / log B`. -/
theorem theta_sub_theta_div_log_le_card {y x B : ℝ} (hxB : x ≤ B) (hB : 1 < B) :
    (θ x - θ y) / log B ≤ #((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime) :=
  (div_le_iff₀ (log_pos hB)).mpr (theta_sub_theta_le_card_mul_log hxB)

/-- `θ(10) = log 210`, the logarithm of the primorial `2 · 3 · 5 · 7`. -/
theorem theta_ten : θ 10 = log 210 := by
  rw [theta_eq_log_primorial, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num,
    show primorial 10 = 210 by decide]
  norm_num

/-- `ψ(3) = log 2 + log 3`: only the primes `2` and `3` contribute to `ψ(3)`. -/
theorem psi_three : ψ 3 = log 2 + log 3 := by
  rw [psi, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, show Ioc 0 3 = {1, 2, 3} by decide]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]

/-- Chebyshev's bound for the second Chebyshev function: `ψ x ≤ x log 4` for every real
cutoff `x ≥ 0`. -/
theorem psi_le_mul_log_four {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ x * Real.log 4 := by
  rw [psi_eq_psi_coe_floor, psi_eq_log_lcmUpto]
  calc
    _ ≤ Real.log ((4 : ℝ) ^ ⌊x⌋₊) := Real.log_le_log
      (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) (by exact_mod_cast Nat.lcmUpto_le_four_pow ⌊x⌋₊)
    _ = (⌊x⌋₊ : ℝ) * Real.log 4 := Real.log_pow ..
    _ ≤ x * Real.log 4 := mul_le_mul_of_nonneg_right (Nat.floor_le hx)
      (Real.log_nonneg (by norm_num))

/-! ### Summatory functions of `Λ log` and `Λ * Λ` -/

/-- **Abel summation for `Λ log`**: for every real `x`,
`∑_{n ≤ x} Λ(n) log n = ψ(x) log x - ∫_1^x ψ(t) dt / t`. For `x < 1` both sides vanish, since `ψ`
vanishes on `[x, 1]`. -/
theorem sum_vonMangoldt_mul_log_eq_psi_mul_log_sub_integral (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n = ψ x * log x - ∫ t in (1 : ℝ)..x, ψ t / t := by
  rcases lt_or_ge x 1 with hx | hx
  · have hI : ∫ t in (1 : ℝ)..x, ψ t / t = ∫ _ in (1 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_ge hx.le] at ht
        rw [psi_eq_zero_of_le_one ht.2, zero_div]
    simp [hI, Nat.floor_eq_zero.2 hx, psi_eq_zero_of_le_one hx.le]
  have hint : MeasureTheory.IntegrableOn (deriv log) (Set.Icc 1 x) := by
    rw [deriv_log']
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc 1 x) ↦
      (one_pos.trans_le ht.1).ne').integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul Λ zero_le_one hx
    (fun t ht ↦ differentiableAt_log (one_pos.trans_le ht.1).ne') hint
  rw [Nat.floor_one, log_one, zero_mul, sub_zero, ← psi_eq_sum_Icc,
    ← intervalIntegral.integral_of_le hx, deriv_log'] at h
  simp_rw [← psi_eq_sum_Icc, inv_mul_eq_div] at h
  -- The term `n = 1` of the sum over `Ioc 0 ⌊x⌋₊` vanishes, as `log 1 = 0`.
  have hsub : ∑ n ∈ Ioc 1 ⌊x⌋₊, Λ n * log n = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n := by
    refine sum_subset (Ioc_subset_Ioc_left zero_le_one) fun n hn hn1 ↦ ?_
    have : n = 1 := by simp only [mem_Ioc] at hn hn1; omega
    simp [this]
  rw [← hsub, mul_comm (ψ x)]
  simp_rw [mul_comm (Λ _)]
  exact h

/-- **Dirichlet's hyperbola method for `Λ * Λ`**: for every real `x`,
`∑_{n ≤ x} (Λ * Λ)(n) = 2 ∑_{a ≤ √x} Λ(a) ψ(x / a) - ψ(√x)²`. -/
theorem sum_vonMangoldt_mul_vonMangoldt_eq_two_mul_sum_sub_sq (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ * Λ) n = 2 * ∑ a ∈ Ioc 0 ⌊√x⌋₊, Λ a * ψ (x / a) - ψ √x ^ 2 := by
  have h := ArithmeticFunction.sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum Λ Λ
    (Nat.sqrt_le ⌊x⌋₊) (Nat.lt_succ_sqrt ⌊x⌋₊)
  have hψ (a : ℕ) : ψ (x / a) = ∑ b ∈ Ioc 0 (⌊x⌋₊ / a), Λ b := by
    rw [psi, Nat.floor_div_natCast]
  have hcomm : ∑ b ∈ Ioc 0 ⌊x⌋₊.sqrt, (∑ a ∈ Ioc 0 (⌊x⌋₊ / b), Λ a) * Λ b =
      ∑ b ∈ Ioc 0 ⌊x⌋₊.sqrt, Λ b * ∑ a ∈ Ioc 0 (⌊x⌋₊ / b), Λ a :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt_floor, psi, Real.nat_floor_real_sqrt_eq_nat_sqrt_floor]
  simp_rw [hψ]
  linear_combination h + hcomm

end Chebyshev
