/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LogSeries
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Polynomial

/-!
# The logarithmic series of Whittaker's function `W`

Whittaker's `W_{κ,μ}(z)` is `e^{-z/2} z^{1/2 + μ} U(1/2 + μ - κ, 1 + 2μ, z)`. If `2μ = n` is a
natural number, then the second parameter of Tricomi's function is `n + 1`, and `W` has a
logarithmic branch point at the origin. This file carries the logarithmic series of `U`
(DLMF 13.2.9) over to `W` (DLMF 13.14.8). It applies to the Coulomb functions of integer angular
momentum `ℓ`, where `μ = ℓ + 1/2` and `n = 2ℓ + 1`.

The series is stated for `1/2 + μ - κ` not a nonpositive integer. If `1/2 + μ - κ = -m`, then `W`
is `e^{-z/2} z^{1/2 + μ}` times a polynomial of degree `m`, for every `μ` (DLMF 13.14.9, where `2μ`
is a natural number). Since `W_{κ,-μ} = W_{κ,μ}` (`Complex.whittakerW_neg`), both formulas also
describe `W_{κ,-n/2}`.

## Main results

* `Complex.whittakerW_natCast_div_two`: DLMF 13.14.8, the logarithmic series of `W_{κ,n/2}(z)`.
* `Complex.whittakerW_add_one_half_add_natCast`: DLMF 13.14.9 for every `μ`, the polynomial case.

## References

* NIST Digital Library of Mathematical Functions, 13.14.8 and 13.14.9,
  <https://dlmf.nist.gov/13.14>.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Complex

/-- **The logarithmic series of Whittaker's function** (DLMF 13.14.8). For a natural number `n`,
for `a = (n + 1)/2 - κ` not a nonpositive integer,
`W_{κ,n/2}(z) = e^{-z/2} z^{(n + 1)/2} U(a, n + 1, z)` with `U` expanded by DLMF 13.2.9. If `a` is
one of `1, …, n` then `1 / Γ(a - n) = 0` and only the finite sum remains. -/
theorem whittakerW_natCast_div_two {κ a : ℂ} {n : ℕ} (hκ : a = (n + 1) / 2 - κ)
    (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (z : ℂ) :
    whittakerW κ (n / 2) z = exp (-z / 2) * z ^ ((n + 1) / 2 : ℂ) *
      ((-1) ^ (n + 1) * (Gamma (a - n))⁻¹ *
          ∑' k : ℕ, (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * z ^ k *
            (log z + digamma (a + k) - digamma (k + 1) - digamma (n + k + 1)) +
        (Gamma a)⁻¹ * ∑ k ∈ range n,
          k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
            (z ^ (k + 1))⁻¹) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hn : ((n + 1) / 2 : ℂ) ≠ 0 := div_ne_zero (Nat.cast_add_one_ne_zero n) two_ne_zero
    rw [whittakerW_def, show (1 / 2 + n / 2 : ℂ) = (n + 1) / 2 by ring, zero_cpow hn]
    simp only [mul_zero, zero_mul]
  rw [← kummerU_natCast_add_one ha n hz, whittakerW_def,
    show (1 / 2 + n / 2 : ℂ) = (n + 1) / 2 by ring, ← hκ,
    show (1 + 2 * (n / 2) : ℂ) = n + 1 by ring]

/-- **The polynomial case of Whittaker's function** (DLMF 13.14.9): if `1/2 + μ - κ = -m` then
`W_{κ,μ}(z) = (-1)ᵐ e^{-z/2} z^{1/2 + μ} ∑_{s ≤ m} C(m, s) (1 + 2μ + s)_{m - s} (-z)^s` for
`z ≠ 0`. -/
theorem whittakerW_add_one_half_add_natCast (m : ℕ) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (μ + 1 / 2 + m) μ z = (-1) ^ m * exp (-z / 2) * z ^ (1 / 2 + μ) *
      ∑ s ∈ range (m + 1),
        (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (1 + 2 * μ + s) * (-z) ^ s := by
  rw [whittakerW_def, show 1 / 2 + μ - (μ + 1 / 2 + m) = -(m : ℂ) by ring,
    (kummerU_neg_nat m (1 + 2 * μ) hz).1]
  ring

end Complex
