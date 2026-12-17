/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.LcmUpto

/-!
# Basic helpers for Chebyshev's `θ` and `ψ`

This file records elementary consequences of linear upper bounds `θ y ≤ c * y` and
`ψ y ≤ c * y` on `[2, ∞)` for Mathlib's Chebyshev functions `Chebyshev.theta` and `Chebyshev.psi`.
Since `0 < θ 2 ≤ ψ 2`, any such bound forces `0 < c`, and since both `θ` and `ψ` vanish below
`2`, the linear bound extends automatically from `[2, ∞)` to `[0, ∞)`.

It also records the differences `ψ(x) - ψ(y)` and `θ(x) - θ(y)` for `y ≤ x` as sums over the
integers, respectively the primes, of the interval `(y, x]`.

## Main results

* `Chebyshev.pos_of_theta_le`, `Chebyshev.pos_of_psi_le`: positivity of `c` from a linear upper
  bound on `θ` or `ψ` on `[2, ∞)`.
* `Chebyshev.theta_le_mul_of_nonneg`, `Chebyshev.psi_le_mul_of_nonneg`: extension of a linear upper
  bound on `θ` or `ψ` from `[2, ∞)` to `[0, ∞)`.
* `Chebyshev.psi_sub_psi_eq_sum_Ioc`, `Chebyshev.theta_sub_theta_eq_sum_Ioc`: for `y ≤ x`, the
  differences `ψ(x) - ψ(y)` and `θ(x) - θ(y)` as sums over the integers and primes of `(y, x]`.
* `Chebyshev.theta_eq_sum_Ioc_ite`: `θ(x)` as a sum over all positive integers `n ≤ x` of the
  prime indicator times `log n`.
* `Chebyshev.theta_ten`: `θ(10) = log 210`.
* `Chebyshev.psi_le_mul_log_four`: the unconditional bound `ψ x ≤ x log 4` for `x ≥ 0`. It
  follows Mathlib's `Chebyshev.theta_le_log4_mul_x`, with `Nat.lcmUpto_le_four_pow` in place of
  `primorial_le_four_pow`.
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

/-- `θ(10) = log 210`, the logarithm of the primorial `2 · 3 · 5 · 7`. -/
theorem theta_ten : θ 10 = log 210 := by
  rw [theta_eq_log_primorial, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num,
    show primorial 10 = 210 by decide]
  norm_num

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

end Chebyshev
