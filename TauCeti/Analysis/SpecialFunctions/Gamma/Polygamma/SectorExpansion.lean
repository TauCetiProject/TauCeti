/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Polygamma

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Asymptotic expansion of the polygamma functions in sectors

For `n ≥ 1` the polygamma function `ψ⁽ⁿ⁾ = Complex.polygamma n` has the asymptotic expansion

`(-1)ⁿ⁺¹ ψ⁽ⁿ⁾(z) ∼ (n - 1)! / zⁿ + n! / (2 zⁿ⁺¹) + ∑_{k ≥ 1} ((2k + n - 1)! / (2k)!) B_{2k} / z²ᵏ⁺ⁿ`

as `z → ∞` in every closed sector `|arg z| ≤ π - δ`, `δ > 0`. The derivative of order `n + 1` of the
remainder in Stirling's series for `log Γ` is the difference between `ψ⁽ⁿ⁾` and the partial sum
(`TauCeti.iteratedDeriv_succ_stirlingSeriesRemainder`), so Stieltjes' sharp bounds for that
derivative give the explicit error bounds below: the error is less than the norm of the first
omitted term divided by a power of `cos (arg z / 2)`.

## Main results

* `Complex.norm_polygamma_sub_polygammaStirlingSum_lt`: the explicit error bound on the slit plane.
* `Complex.norm_polygamma_sub_polygammaStirlingSum_lt_of_abs_arg_le`: the uniform error bound in a
  closed sector `|arg z| ≤ π - δ`.
* `Complex.isBigO_polygamma_sub_partialSum`: the asymptotic expansion.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 5.15.8 and 5.15.9.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (3.12), p. 55.
-/

public section

open Asymptotics Bornology Filter TauCeti
open scoped Nat Real

namespace Complex

/-- The difference between a polygamma function and its Stirling sum is a derivative of the
remainder in Stirling's series. -/
private theorem polygamma_sub_polygammaStirlingSum {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    polygamma n z - (-1) ^ (n + 1) * polygammaStirlingSum n N z =
      iteratedDeriv (n + 1) (stirlingSeriesRemainder (N + 1)) z := by
  rw [iteratedDeriv_succ_stirlingSeriesRemainder (N + 1) hn hz, Nat.add_sub_cancel]
  ring

/-- The derivative of a Stirling term which enters the error bounds. -/
private theorem abs_iteratedDeriv_stirlingTerm {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv (n + 1) (stirlingTerm (N + 1)) x| =
      |(bernoulli (2 * N + 2) : ℝ)| * (2 * N + 3).ascFactorial (n - 1) / x ^ (2 * N + n + 2) := by
  rw [iteratedDeriv_succ_stirlingTerm (Nat.succ_pos N) hn x, abs_mul, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hx _)]
  congr 2
  omega

/-- **Error bound for the asymptotic expansion of the polygamma functions**: for `n ≥ 1`, every `N`
and `z` in the slit plane, the difference between `ψ⁽ⁿ⁾(z)` and the terms of its expansion up to
`B_{2N}` is less than the norm of the first omitted term divided by
`cos (arg z / 2) ^ (2N + n + 3)`. -/
theorem norm_polygamma_sub_polygammaStirlingSum_lt {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ‖polygamma n z - (-1) ^ (n + 1) * polygammaStirlingSum n N z‖ <
      |(bernoulli (2 * N + 2) : ℝ)| * (2 * N + 3).ascFactorial (n - 1) / ‖z‖ ^ (2 * N + n + 2) /
        Real.cos (z.arg / 2) ^ (2 * N + n + 3) := by
  have h := norm_iteratedDeriv_stirlingSeriesRemainder_lt (Nat.succ_pos N) (n + 1) hz
  rwa [abs_iteratedDeriv_stirlingTerm hn N (norm_nonneg z),
    ← polygamma_sub_polygammaStirlingSum hn N hz,
    show 2 * (N + 1) + (n + 1) = 2 * N + n + 3 by ring] at h

/-- The error bound for the asymptotic expansion of the polygamma functions, uniformly in a closed
sector: for `n ≥ 1`, every `N`, `δ > 0` and `z ≠ 0` with `|arg z| ≤ π - δ`, the difference between
`ψ⁽ⁿ⁾(z)` and the terms of its expansion up to `B_{2N}` is less than the norm of the first omitted
term divided by `sin (δ / 2) ^ (2N + n + 3)`. -/
theorem norm_polygamma_sub_polygammaStirlingSum_lt_of_abs_arg_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖polygamma n z - (-1) ^ (n + 1) * polygammaStirlingSum n N z‖ <
      |(bernoulli (2 * N + 2) : ℝ)| * (2 * N + 3).ascFactorial (n - 1) / ‖z‖ ^ (2 * N + n + 2) /
        Real.sin (δ / 2) ^ (2 * N + n + 3) := by
  have h := norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le (Nat.succ_pos N) (n + 1)
    hδ hz hz0
  rwa [abs_iteratedDeriv_stirlingTerm hn N (norm_nonneg z),
    ← polygamma_sub_polygammaStirlingSum hn N (mem_slitPlane_of_abs_arg_le hδ hz hz0),
    show 2 * (N + 1) + (n + 1) = 2 * N + n + 3 by ring] at h

/-- **Asymptotic expansion of the polygamma functions** (DLMF 5.15.8, 5.15.9): for `n ≥ 1`, `δ > 0`
and every `N`, the difference between `ψ⁽ⁿ⁾(z)` and the terms of its expansion up to `B_{2N}` is
`O(z^{-(2N + n + 2)})` as `z → ∞` in the closed sector `|arg z| ≤ π - δ`. -/
theorem isBigO_polygamma_sub_partialSum {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ polygamma n z - (-1) ^ (n + 1) *
        ((n - 1)! / z ^ n + n ! / (2 * z ^ (n + 1)) +
          ∑ k ∈ Finset.Icc 1 N, ((2 * k + n - 1)! / (2 * k)! : ℂ) *
            bernoulli (2 * k) / z ^ (2 * k + n)))
      =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π - δ}] fun z ↦ (z ^ (2 * N + n + 2))⁻¹ := by
  refine .of_bound (|(bernoulli (2 * N + 2) : ℝ)| * (2 * N + 3).ascFactorial (n - 1) /
    Real.sin (δ / 2) ^ (2 * N + n + 3)) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ne_cobounded 0] with z hz0 hz
  rw [← polygammaStirlingSum_eq_factorial_div hn, norm_inv, norm_pow]
  refine (norm_polygamma_sub_polygammaStirlingSum_lt_of_abs_arg_le hn N hδ hz hz0).le.trans_eq ?_
  ring

end Complex
