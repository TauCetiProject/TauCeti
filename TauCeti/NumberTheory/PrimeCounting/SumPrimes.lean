/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.WeakPNT
import TauCeti.NumberTheory.AbelSummation.Basic

/-!
# Sums of primes

The prime number theorem, in the form `θ x ~ x` (`Chebyshev.isEquivalent_theta_id`), determines
the growth of the sum of the primes up to `x`:
`∑_{p ≤ x} p ~ x ^ 2 / (2 log x)`.

Partial summation with the weight `t` turns `θ x ~ x` into `∑_{p ≤ x} p log p ~ x ^ 2 / 2`. The
weight `log p` is then removed by comparing it with `log x` from both sides: `log p ≤ log x` for
every prime `p ≤ x`, while the primes `p ≤ x / log x`, the only ones with `log p` noticeably
smaller than `log x`, contribute at most `(x / log x + 1) * (x / log x)`, which is
`o(x ^ 2 / log x)`.

Taking the difference at `2 Q` and at `Q` gives the sum of the primes in `(Q, 2 Q]`, asymptotic to
`(3 / 2) Q ^ 2 / log Q`. This is the main term of the first moment of prime twists of a
Rankin–Selberg `L`-function in the argument of Luo, Rudnick and Sarnak
(`TauCeti.DirichletCharacter.tendsto_sum_primeTwistModuli_div`).

## Main results

* `TauCeti.tendsto_sum_primesLE_mul_log_div_sq`: `(∑_{p ≤ x} p log p) / x ^ 2 → 1 / 2`.
* `TauCeti.tendsto_sum_primesLE_div`: `(∑_{p ≤ x} p) / (x ^ 2 / log x) → 1 / 2`.
* `TauCeti.isEquivalent_sum_primesLE`: `∑_{p ≤ x} p ~ x ^ 2 / (2 log x)`.

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, proof of Proposition 3.1, for the use of the dyadic sum of primes.
-/

public section

open Filter Finset Asymptotics
open scoped Topology

namespace TauCeti

/-- The sum of `p log p` over the primes `p ≤ x` is asymptotic to `x ^ 2 / 2`: partial summation
with the weight `t` applied to the prime number theorem `θ x ~ x`. -/
theorem tendsto_sum_primesLE_mul_log_div_sq :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * Real.log p) / x ^ 2) atTop
      (𝓝 (1 / 2)) := by
  set c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log n else 0
  -- The partial sums of `c` are the Chebyshev function `θ`.
  have hθ : Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, c n) atTop (𝓝 1) := by
    refine Chebyshev.tendsto_theta_div_atTop.congr fun x ↦ ?_
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_one, sum_filter,
      inv_mul_eq_div]
  have h := tendsto_rpow_inv_mul_sum_Icc_rpow_mul (τ := 1) (by norm_num) hθ
  rw [one_add_one_eq_two] at h
  refine h.congr fun x ↦ ?_
  rw [Real.rpow_two, inv_mul_eq_div, Nat.primesLE_eq_filter_Icc_one, sum_filter]
  simp [c, mul_ite]

/-- Splitting the primes at `y > 1`: those `p ≤ y` contribute at most `(y + 1) y`, and every
other prime is at most `p log p / log y`. -/
private theorem sum_primesLE_le_add_div_log {y : ℝ} (hy : 1 < y) (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, (p : ℝ) ≤
      (y + 1) * y + (∑ p ∈ Nat.primesLE n, (p : ℝ) * Real.log p) / Real.log y := by
  have hlogy0 : 0 < Real.log y := Real.log_pos hy
  have hterm (p : ℕ) (hp : p.Prime) :
      (p : ℝ) ≤ (if (p : ℝ) ≤ y then y else 0) + p * Real.log p / Real.log y := by
    have hp0 : (0 : ℝ) < p := mod_cast hp.pos
    split_ifs with hpy
    · have : 0 ≤ p * Real.log p / Real.log y :=
        div_nonneg (mul_nonneg hp0.le (Real.log_nonneg (mod_cast hp.one_lt.le))) hlogy0.le
      linarith
    · rw [zero_add, le_div_iff₀ hlogy0]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) (not_le.mp hpy).le) hp0.le
  have hcard : (#((Nat.primesLE n).filter fun p : ℕ ↦ (p : ℝ) ≤ y) : ℝ) ≤ y + 1 := by
    have h := card_le_card (s := (Nat.primesLE n).filter (fun p : ℕ ↦ (p : ℝ) ≤ y))
      (t := range (⌊y⌋₊ + 1)) fun p hp ↦ by
        rw [mem_filter] at hp
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2))
    rw [card_range] at h
    have := Nat.floor_le (by linarith : 0 ≤ y)
    exact (Nat.cast_le.mpr h).trans (by push_cast; linarith)
  calc ∑ p ∈ Nat.primesLE n, (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE n,
          ((if (p : ℝ) ≤ y then y else 0) + p * Real.log p / Real.log y) :=
        sum_le_sum fun p hp ↦ hterm p (Nat.mem_primesLE.mp hp).2
    _ = #((Nat.primesLE n).filter fun p : ℕ ↦ (p : ℝ) ≤ y) * y +
          (∑ p ∈ Nat.primesLE n, (p : ℝ) * Real.log p) / Real.log y := by
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, sum_div]
    _ ≤ (y + 1) * y + (∑ p ∈ Nat.primesLE n, (p : ℝ) * Real.log p) / Real.log y := by
        gcongr

/-- **The sum of the primes up to `x`**, in quotient form:
`(∑_{p ≤ x} p) / (x ^ 2 / log x) → 1 / 2`. -/
theorem tendsto_sum_primesLE_div :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) / (x ^ 2 / Real.log x)) atTop
      (𝓝 (1 / 2)) := by
  have hT := tendsto_sum_primesLE_mul_log_div_sq
  have hll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hratio : Tendsto (fun x : ℝ ↦ (1 - Real.log (Real.log x) / Real.log x)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hll).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hsmall : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹ + x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).add tendsto_inv_atTop_zero
  have hup := hsmall.add (hT.mul hratio)
  rw [zero_add, mul_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT hup ?_ ?_
  · -- Lower bound: `log p ≤ log x` for every prime `p ≤ x`.
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [div_div_eq_mul_div, sum_mul]
    gcongr with p hp
    · exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    · exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
  · -- Upper bound: split the primes at `y = x / log x`.
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    set L := Real.log x
    set y := x / L
    have hL : 0 < L := Real.log_pos hx
    have hxy : y * L = x := div_mul_cancel₀ x hL.ne'
    have hy : 1 < y := by
      rw [one_lt_div hL]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    have hlogy : Real.log y = L - Real.log L := Real.log_div (by linarith) hL.ne'
    have hlogy0 : 0 < Real.log y := Real.log_pos hy
    have hkey := sum_primesLE_le_add_div_log hy ⌊x⌋₊
    calc (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) / (x ^ 2 / L)
        ≤ ((y + 1) * y + (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * Real.log p) / Real.log y) /
            (x ^ 2 / L) := by gcongr
      _ = L⁻¹ + x⁻¹ + (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * Real.log p) / x ^ 2 *
            (1 - Real.log L / L)⁻¹ := by
        have hy0 : y ≠ 0 := by positivity
        rw [hlogy] at hlogy0 ⊢
        rw [← hxy]
        field_simp

/-- **The sum of the primes up to `x`** is asymptotic to `x ^ 2 / (2 log x)`. -/
theorem isEquivalent_sum_primesLE :
    (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) ~[atTop]
      fun x ↦ x ^ 2 / (2 * Real.log x) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.log_pos hx
    positivity
  · have h := tendsto_sum_primesLE_div.const_mul 2
    rw [mul_one_div_cancel two_ne_zero] at h
    refine h.congr fun x ↦ ?_
    rw [Pi.div_apply]
    ring

end TauCeti
