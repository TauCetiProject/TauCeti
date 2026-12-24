/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues

/-!
# The Euler product of `ζ(k)` over the reals, with the cases `ζ(2)` and `ζ(4)`

For `k ≥ 2`, Euler's product formula for `ζ(k) = ∑ n⁻ᵏ` gives `∏ₚ (1 - 1/pᵏ) = 1/ζ(k)`, the product
over all primes. With `ζ(2) = π² / 6` (`hasSum_zeta_two`) this is `∏ₚ (1 - 1/p²) = 6/π²`, the
probability that an integer is squarefree, or that two integers are coprime, and the shape of the
Euler products of local densities that are `1 - 1/p²` at almost every prime. With
`ζ(4) = π⁴ / 90` (`hasSum_zeta_four`) it is `∏ₚ (1 - 1/p⁴) = 90/π⁴`.

Mathlib states the Euler product of the Riemann zeta function over `ℂ`
(`riemannZeta_eulerProduct_hasProd`). The real form here is obtained directly from the
completely multiplicative function `n ↦ 1/nᵏ` on `ℝ`.

The Dirichlet series of the Möbius function gives the same constant as a sum:
`∑ μ(n)/n² = 1/ζ(2) = 6/π²`.

## Main results

* `TauCeti.hasProd_one_sub_one_div_prime_pow`: for `k ≥ 2`, the product over the primes of
  `1 - 1/pᵏ` is `(∑ 1/nᵏ)⁻¹`.
* `TauCeti.hasProd_one_sub_one_div_prime_sq`: the product over the primes of `1 - 1/p²` is
  `6/π²`.
* `TauCeti.tprod_one_sub_one_div_prime_sq`: the same as an equality of `tprod`.
* `TauCeti.hasProd_one_sub_one_div_prime_pow_four`: the product over the primes of `1 - 1/p⁴` is
  `90/π⁴`.
* `TauCeti.summable_moebius_div_sq`, `TauCeti.tsum_moebius_div_sq`: `∑ μ(n)/n²` converges
  absolutely to `6/π²`.
-/

public section

open Real
open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-- **Euler's product for `1/ζ(k)`.** For `k ≥ 2`, the product over all primes of `1 - 1/pᵏ`
converges to the reciprocal of `∑ 1/nᵏ`. -/
theorem hasProd_one_sub_one_div_prime_pow {k : ℕ} (hk : 2 ≤ k) :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ k) (∑' n : ℕ, 1 / (n : ℝ) ^ k)⁻¹ := by
  -- The completely multiplicative function `n ↦ 1/nᵏ`, which vanishes at `0`.
  let f : ℕ →*₀ ℝ :=
    { toFun n := 1 / (n : ℝ) ^ k
      map_zero' := by simp [zero_pow (by omega : k ≠ 0)]
      map_one' := by simp
      map_mul' m n := by push_cast; ring }
  have hf (n : ℕ) : f n = 1 / (n : ℝ) ^ k := (rfl)
  have hs : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ k := Real.summable_one_div_nat_pow.2 (by omega)
  have hsum : Summable (‖f ·‖) := by
    simpa [hf, abs_of_nonneg] using hs
  have hpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ k :=
    hs.tsum_pos (fun n ↦ by positivity) 1 (by simp)
  have H := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  rw [funext hf] at H
  simpa [hf] using H.inv₀ hpos.ne'

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` converges to
`6/π²`. -/
theorem hasProd_one_sub_one_div_prime_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2) (6 / π ^ 2) := by
  have h := hasProd_one_sub_one_div_prime_pow (k := 2) le_rfl
  rwa [hasSum_zeta_two.tsum_eq, inv_div] at h

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` is `6/π²`. -/
theorem tprod_one_sub_one_div_prime_sq :
    ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) = 6 / π ^ 2 :=
  hasProd_one_sub_one_div_prime_sq.tprod_eq

/-- **Euler's product for `1/ζ(4)`.** The product over all primes of `1 - 1/p⁴` converges to
`90/π⁴`. -/
theorem hasProd_one_sub_one_div_prime_pow_four :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 4) (90 / π ^ 4) := by
  have h := hasProd_one_sub_one_div_prime_pow (k := 4) (by norm_num)
  rwa [hasSum_zeta_four.tsum_eq, inv_div] at h

/-- The series `∑ μ(n) / n²` converges absolutely, by comparison with `∑ 1 / n²`. -/
theorem summable_moebius_div_sq : Summable fun n : ℕ ↦ (μ n : ℝ) / (n : ℝ) ^ 2 := by
  refine (Real.summable_one_div_nat_pow.2 one_lt_two).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  gcongr
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- `∑ μ(n) / n² = 6 / π²`, the reciprocal of `ζ(2) = π² / 6`. -/
theorem tsum_moebius_div_sq : ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre, riemannZeta_two] at h
  have hsum : LSeries (fun n ↦ (μ n : ℂ)) 2 =
      ((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) : ℝ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term, hn]
  rw [hsum] at h
  have hreal : (Real.pi ^ 2 / 6) * (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 1 := by
    exact_mod_cast h
  exact (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).2 (by linarith)

end TauCeti
