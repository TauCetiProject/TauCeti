/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Cos.Pow

/-!
# The moments of the Chebyshev weight

The Chebyshev weight `Polynomial.Chebyshev.measureT` is `dx / √(1 - x²)` on `(-1, 1)`. Under
`x = cos θ` its integrals become integrals over `[0, π]`, so its moments are the Wallis integrals
of `cos` (`TauCeti.integral_cos_pow_even`, `TauCeti.integral_cos_pow_odd`).

## Main statements

* `Polynomial.Chebyshev.integral_pow_measureT`: for every `k`, `∫ x ^ k ∂measureT` is
  `π * C(k, k / 2) / 2 ^ k` for even `k` and `0` for odd `k`.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23 (1975), §1.12 and
  §2.4 (Chebyshev polynomials of the first kind and their weight `(1 - x²)^(-1/2)`).
-/

public section

open MeasureTheory Real intervalIntegral

namespace Polynomial.Chebyshev

/-- **The moments of the Chebyshev weight.** For every `k`, `∫ x ^ k ∂measureT` is
`π * C(k, k / 2) / 2 ^ k` for even `k` and `0` for odd `k`. -/
theorem integral_pow_measureT (k : ℕ) :
    ∫ x, x ^ k ∂measureT =
      if Even k then π * (k.choose (k / 2)) / 2 ^ k else 0 := by
  rw [integral_measureT_eq_integral_cos (f := fun x => x ^ k)]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte]
    rw [TauCeti.integral_cos_pow_even, Nat.mul_div_cancel_left _ (by norm_num),
      ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact TauCeti.integral_cos_pow_odd m

end Polynomial.Chebyshev
