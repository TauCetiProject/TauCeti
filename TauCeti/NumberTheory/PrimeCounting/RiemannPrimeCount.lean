/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Riemann's weighted prime count

Riemann's prime-power counting function is
`π*(x) = ∑_{n ≤ x} Λ(n) / log n`.
Since `Λ(p ^ k) / log (p ^ k) = 1 / k`, it counts each prime power `p ^ k ≤ x` with weight
`1 / k`, so that `π*(x) = ∑_{k ≥ 1} π(x ^ (1 / k)) / k` for `x ≥ 0`, a sum with finitely many
nonzero terms. It is the prime count to which the explicit formula for `ψ` transfers with no
`ψ - θ` correction: Abel summation against `ψ` gives
`π*(x) = ψ(x) / log x + ∫₂ˣ ψ(t) / (t log² t) dt` for `x ≥ 2`, the analogue of
`Chebyshev.primeCounting_eq_theta_div_log_add_integral` for `π` and `θ`.

## Main results

* `TauCeti.riemannPrimeCount`: the function `π*`.
* `TauCeti.riemannPrimeCount_eq_sum_primeCounting`:
  `π*(x) = ∑_{1 ≤ k ≤ log x / log 2} π(x^{1/k}) / k` for `x ≥ 0`, and
  `TauCeti.riemannPrimeCount_eq_tsum` the same sum over all `k ≥ 1`.
* `TauCeti.riemannPrimeCount_eq_psi_div_log_add_integral`: the Abel summation identity above.

## References

* B. Riemann, *Über die Anzahl der Primzahlen unter einer gegebenen Grösse* (1859). Riemann's
  `f(x)` is the half-weight version `π*₀` (`TauCeti.riemannPrimeCountHalf`), which takes the
  average of the left and right limits at a jump; `π*` is its right-continuous counterpart.
* The grouping by exponent uses Mathlib's `Chebyshev.sum_PrimePow_eq_sum_sum`, and the Abel
  summation follows Mathlib's proof of `Chebyshev.primeCounting_eq_theta_div_log_add_integral`.
-/

public section

open Finset Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- **Riemann's prime-power counting function** `π*(x) = ∑_{n ≤ x} Λ(n) / log n`: each prime power
`p ^ k ≤ x` is counted with weight `1 / k`. It vanishes for `x < 2`. -/
noncomputable def riemannPrimeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / log n

theorem riemannPrimeCount_def (x : ℝ) :
    riemannPrimeCount x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / log n := (rfl)

theorem riemannPrimeCount_nonneg (x : ℝ) : 0 ≤ riemannPrimeCount x :=
  sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt.div_log_nonneg n

theorem riemannPrimeCount_mono : Monotone riemannPrimeCount := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    fun n _ _ ↦ ArithmeticFunction.vonMangoldt.div_log_nonneg n

theorem riemannPrimeCount_eq_riemannPrimeCount_coe_floor (x : ℝ) :
    riemannPrimeCount x = riemannPrimeCount ⌊x⌋₊ := by
  simp [riemannPrimeCount_def]

theorem riemannPrimeCount_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : riemannPrimeCount x = 0 := by
  refine sum_eq_zero fun n hn ↦ ?_
  have h2 := Nat.floor_lt' (n := 2) two_ne_zero |>.mpr (by exact_mod_cast hx)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by have := (mem_Ioc.mp hn).2; omega
  · rw [ArithmeticFunction.map_zero, zero_div]
  · rw [ArithmeticFunction.vonMangoldt_apply_one, zero_div]

/-- `π*(x) = ∑_{1 ≤ k ≤ N} π(x^{1/k}) / k` for `x ≥ 0` and any `N ≥ ⌊log x / log 2⌋₊`. -/
theorem riemannPrimeCount_eq_sum_primeCounting' {x : ℝ} (hx : 0 ≤ x) {N : ℕ}
    (hN : ⌊log x / log 2⌋₊ ≤ N) :
    riemannPrimeCount x = ∑ k ∈ Icc 1 N, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) / k := by
  have hΛ : ∀ n, Λ n / log n = if IsPrimePow n then Λ n / log n else 0 := fun n ↦ by
    split_ifs with h
    · rfl
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, zero_div]
  rw [riemannPrimeCount_def, sum_congr rfl fun n _ ↦ hΛ n, ← sum_filter,
    Chebyshev.sum_PrimePow_eq_sum_sum' _ hx hN]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt.div_log_prime_pow
      (mem_filter.mp hp).2 k, sum_const, nsmul_eq_mul, ← Nat.primesLE_eq_filter_Ioc_zero,
    Nat.primesLE_card_eq_primeCounting, mul_one_div]

/-- **Riemann's weighted count as a sum of prime counts**:
`π*(x) = ∑_{1 ≤ k ≤ log x / log 2} π(x^{1/k}) / k` for `x ≥ 0`. -/
theorem riemannPrimeCount_eq_sum_primeCounting {x : ℝ} (hx : 0 ≤ x) :
    riemannPrimeCount x =
      ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / k)⌋₊ : ℝ) / k :=
  riemannPrimeCount_eq_sum_primeCounting' hx le_rfl

/-- `π*(x) = ∑_{k ≥ 1} π(x^{1/k}) / k` for `x ≥ 0`, the terms with `x^{1/k} < 2` being zero. -/
theorem riemannPrimeCount_eq_tsum {x : ℝ} (hx : 0 ≤ x) :
    riemannPrimeCount x =
      ∑' k : ℕ, (Nat.primeCounting ⌊x ^ ((1 : ℝ) / (k + 1))⌋₊ : ℝ) / (k + 1) := by
  set K := ⌊log x / log 2⌋₊
  set g : ℕ → ℝ := fun k ↦ (Nat.primeCounting ⌊x ^ ((1 : ℝ) / (k + 1))⌋₊ : ℝ) / (k + 1)
  -- Every term beyond the `K`-th is the difference of two equal groupings of `π*(x)`.
  have hg : ∀ k ∉ range K, g k = 0 := fun k hk ↦ by
    have hK : K ≤ k := by simpa using hk
    have h := (riemannPrimeCount_eq_sum_primeCounting' hx (N := k + 1) (by omega)).symm.trans
      (riemannPrimeCount_eq_sum_primeCounting' hx (N := k) hK)
    rw [sum_Icc_succ_top (by omega), add_eq_left] at h
    simpa [g] using h
  rw [tsum_eq_sum hg, riemannPrimeCount_eq_sum_primeCounting hx, ← Ico_add_one_right_eq_Icc,
    range_eq_Ico, ← sum_Ico_add' (a := 0) (c := 1)]
  simp [g, K]

/-- **Abel summation for Riemann's weighted count**: for `x ≥ 2`,
`π*(x) = ψ(x) / log x + ∫₂ˣ ψ(t) / (t log² t) dt`. -/
theorem riemannPrimeCount_eq_psi_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    riemannPrimeCount x = ψ x / log x + ∫ t in 2..x, ψ t / (t * log t ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ Λ n
  have hsum : riemannPrimeCount x = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * a n := by
    rw [riemannPrimeCount_def, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [a, div_eq_inv_mul]
  rw [hsum, sum_mul_eq_sub_integral_mul₁ a (f := fun n ↦ (log n)⁻¹) (by simp [a]) (by simp [a]),
    ← intervalIntegral.integral_of_le hx]
  · have int_deriv (f : ℝ → ℝ) :
        ∫ u in 2..x, deriv (fun x ↦ (log x)⁻¹) u * f u =
        ∫ u in 2..x, f u * -(u * log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ ↦ by simp [field]
    rw [int_deriv]
    simp only [a, ← Chebyshev.psi_eq_sum_Icc, mul_neg, intervalIntegral.integral_neg,
      sub_neg_eq_add, div_eq_mul_inv, mul_comm (ψ x)]
  · intro z ⟨hz, _⟩
    have : z ≠ 0 := by linarith
    have : log z ≠ 0 := by apply log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
    have : z ≠ 0 := by linarith
    have : log z ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 <| log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by fun_prop

end TauCeti
