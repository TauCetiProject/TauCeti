/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.AbelSummation.Basic
import TauCeti.NumberTheory.PrimeCounting

/-!
# Abel summation against the Chebyshev function

A weighted logarithmic prime sum on `(a, b]` equals a difference of boundary terms
minus the integral of the weight's derivative against `θ`. The derivative may be singular
at either endpoint if the weight is continuous on `[a, b]` and its interior derivative is
interval integrable.

For `b ≥ 2`, the inclusive sum over primes at most `b` uses just the upper boundary term.
This is the prime-weighted form of Mathlib's `sum_mul_eq_sub_integral_mul₁`.
-/

public section

namespace TauCeti

open Finset MeasureTheory Set

/-- Abel summation against `θ` on `(a, b]` for a continuous weight with an integrable
interior derivative. -/
theorem sum_filter_primesLE_mul_log_eq_sub_sub_integral {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hg' : IntervalIntegrable g' volume a b) :
    ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ a < (p : ℝ)), g p * Real.log p =
      g b * Chebyshev.theta b - g a * Chebyshev.theta a -
        ∫ t in a..b, g' t * Chebyshev.theta t := by
  have h := sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt
    (fun p : ℕ ↦ if p.Prime then Real.log p else 0) hab hc hg hg'
  rw [sum_Ioc_mul_ite_prime_eq_sum_filter_primesLE] at h
  simpa only [← sum_filter, ← Chebyshev.theta_eq_sum_Icc] using h

/-- The uncentered Abel identity for a continuous weight with an integrable interior derivative.
Taking `g = f / log` makes the summand equal to `f p` at each prime. -/
theorem sum_primesLE_mul_log_eq_sub_integral {g g' : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hc : ContinuousOn g (Icc 2 x)) (hg : ∀ t ∈ Ioo 2 x, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume 2 x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, g p * Real.log p =
      g x * Chebyshev.theta x - ∫ t in (2 : ℝ)..x, g' t * Chebyshev.theta t := by
  have h := sum_filter_primesLE_mul_log_eq_sub_sub_integral hx hc hg hg'
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have htwo : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by
    rw [hfloor]
    decide
  have hθ₂ : Chebyshev.theta 2 = Real.log 2 := by
    simp only [Chebyshev.theta_eq_sum_primesLE, htwo, sum_singleton, Nat.cast_ofNat]
  rw [Nat.sum_primesLE_floor_eq_add_filter_gt (fun p ↦ g p * Real.log p) hx,
    htwo, sum_singleton, Nat.cast_ofNat, h, hθ₂]
  ring

end TauCeti
