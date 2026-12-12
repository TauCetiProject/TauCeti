/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# The Euler product of `ζ(2)` over the reals

Euler's product formula for `ζ(2) = ∑ n⁻² = π² / 6` (`hasSum_zeta_two`) gives
`∏ₚ (1 - 1/p²) = 6/π²`, the product over all primes. This is the probability that an integer is
squarefree, or that two integers are coprime, and it is the shape of the Euler products of local
densities that are `1 - 1/p²` at almost every prime.

Mathlib states the Euler product of the Riemann zeta function over `ℂ`
(`riemannZeta_eulerProduct_hasProd`). The real form here is obtained directly from the
completely multiplicative function `n ↦ 1/n²` on `ℝ`.

## Main results

* `TauCeti.hasProd_one_sub_one_div_prime_sq`: the product over the primes of `1 - 1/p²` is
  `6/π²`.
* `TauCeti.tprod_one_sub_one_div_prime_sq`: the same as an equality of `tprod`.
-/

public section

open Real

namespace TauCeti

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` converges to
`6/π²`. -/
theorem hasProd_one_sub_one_div_prime_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2) (6 / π ^ 2) := by
  -- The completely multiplicative function `n ↦ 1/n²`, which vanishes at `0`.
  let f : ℕ →*₀ ℝ :=
    { toFun n := 1 / (n : ℝ) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' m n := by push_cast; ring }
  have hf (n : ℕ) : f n = 1 / (n : ℝ) ^ 2 := (rfl)
  have hsum : Summable (‖f ·‖) := by
    simpa [hf, abs_of_nonneg] using hasSum_zeta_two.summable
  have H := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  rw [funext hf, hasSum_zeta_two.tsum_eq] at H
  simpa [hf] using H.inv₀ (by positivity)

/-- **Euler's product for `1/ζ(2)`.** The product over all primes of `1 - 1/p²` is `6/π²`. -/
theorem tprod_one_sub_one_div_prime_sq :
    ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) = 6 / π ^ 2 :=
  hasProd_one_sub_one_div_prime_sq.tprod_eq

end TauCeti
