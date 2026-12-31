/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Polynomial

/-!
# The Whittaker function `W_{κ,μ}` at `μ = ±n/2`

Whittaker's `W_{κ,μ}(z) = e^{-z/2} z^{½+μ} U(½ + μ - κ, 1 + 2μ, z)` is not a combination of
`M_{κ,μ}` and `M_{κ,-μ}` when `2μ` is an integer `±n`, since those two are then undefined or
proportional. Its expansion at the origin is instead read off from that of Tricomi's function at
`b = n + 1`. If `κ - (n + 1) / 2` is not a natural number, this is a series with a logarithm (DLMF
13.14.8). If `κ - (n + 1) / 2 = m` is a natural number, then `W_{κ,±n/2}` is
`e^{-z/2} z^{(n+1)/2}` times a polynomial of degree `m` (DLMF 13.14.9); this case holds for every
complex `μ` in place of `n / 2`, with `κ = ½ + μ + m`.

The statements are for `μ = n / 2`. They apply to `μ = -n / 2` through the symmetry
`Complex.whittakerW_neg`, `Complex.whittakerWLog_neg`.

## Main results

* `Complex.hasSum_whittakerWLog_natCast_div_two`, `Complex.hasSum_whittakerW_natCast_div_two`:
  DLMF 13.14.8 on the logarithmic plane, and on the principal branch for `z ≠ 0`.
* `Complex.whittakerWLog_half_add_add_natCast`, `Complex.whittakerW_half_add_add_natCast`:
  the polynomial case, containing DLMF 13.14.9, on the logarithmic plane and for `z ≠ 0`.

## References

* NIST Digital Library of Mathematical Functions, 13.14.8 and 13.14.9,
  <https://dlmf.nist.gov/13.14.E8>, <https://dlmf.nist.gov/13.14.E9>.
-/

public section

open Finset
open scoped Nat

namespace Complex

/-- **DLMF 13.14.8** on the logarithmic plane: for a natural number `n` with
`κ - (n + 1) / 2 ∉ {0, 1, 2, …}` and every complex `w`, the logarithmic series of `W_{κ,n/2}(e^w)`
converges to `W_{κ,n/2}(e^w)` minus the finite sum of negative powers of `e^w`. See
`Complex.hasSum_whittakerW_natCast_div_two` for the formula. -/
theorem hasSum_whittakerWLog_natCast_div_two {κ : ℂ} (n : ℕ)
    (hκ : ∀ m : ℕ, κ ≠ (n + 1) / 2 + m) (w : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) * exp (-exp w / 2) * exp ((n + 1) / 2 * w) /
        (n ! * Gamma ((1 - n) / 2 - κ)) *
        ((ascPochhammer ℂ k).eval ((n + 1) / 2 - κ) /
            ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) * exp w ^ k *
          (w + digamma ((n + 1) / 2 - κ + k) - digamma (1 + k) - digamma (n + k + 1))))
      (whittakerWLog κ (n / 2) w -
        exp (-exp w / 2) * exp ((n + 1) / 2 * w) / Gamma ((n + 1) / 2 - κ) *
          ∑ k ∈ Icc 1 n, (k - 1)! * (ascPochhammer ℂ (n - k)).eval ((1 - n) / 2 + κ + k) /
            (n - k)! / exp w ^ k) := by
  have h := (hasSum_kummerULog_natCast_add_one (a := (n + 1) / 2 - κ)
    (fun m hm => hκ m (by linear_combination -hm)) n w).mul_left
      (exp (-exp w / 2) * exp ((n + 1) / 2 * w))
  rw [show ((n : ℂ) + 1) / 2 - κ - n = (1 - n) / 2 - κ by ring,
    show 1 - (((n : ℂ) + 1) / 2 - κ) = (1 - n) / 2 + κ by ring] at h
  convert h using 1
  · funext k
    ring
  · rw [whittakerWLog_def, show (1 : ℂ) / 2 + n / 2 = (n + 1) / 2 by ring,
      show (1 : ℂ) + 2 * (n / 2) = n + 1 by ring]
    ring

/-- **DLMF 13.14.8**: for a natural number `n` with `κ - (n + 1) / 2 ∉ {0, 1, 2, …}` and `z ≠ 0`,
with `a = (n + 1) / 2 - κ`,

`W_{κ,n/2}(z) = (-1)ⁿ⁺¹ e^{-z/2} z^{(n+1)/2} / (n! Γ(a - n)) ∑ₖ (a)ₖ / ((n + 1)ₖ k!) zᵏ
    (log z + ψ(a + k) - ψ(1 + k) - ψ(n + k + 1))
  + e^{-z/2} z^{(n+1)/2} / Γ(a) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a + k)ₙ₋ₖ / (n - k)! z⁻ᵏ`,

where `a - n = (1 - n) / 2 - κ` and `1 - a = (1 - n) / 2 + κ`. By `Complex.whittakerW_neg` this is
also the expansion of `W_{κ,-n/2}`.

DLMF writes the coefficients of the finite sum with the quotient `(-1)ⁿ / (Γ(a - n) (1 - a)ₖ)` in
place of `(1 - a + k)ₙ₋ₖ / Γ(a)`. The two agree where `(1 - a)ₖ ≠ 0`, and the form here also covers
`a ∈ {1, …, n}`. The hypothesis on `κ` is needed: `W_{1/2,0}(z) = e^{-z/2} z^{1/2}`, while the right
side vanishes at `a = n = 0`. -/
theorem hasSum_whittakerW_natCast_div_two {κ : ℂ} (n : ℕ)
    (hκ : ∀ m : ℕ, κ ≠ (n + 1) / 2 + m) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) * exp (-z / 2) * z ^ (((n : ℂ) + 1) / 2) /
        (n ! * Gamma ((1 - n) / 2 - κ)) *
        ((ascPochhammer ℂ k).eval ((n + 1) / 2 - κ) /
            ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) * z ^ k *
          (log z + digamma ((n + 1) / 2 - κ + k) - digamma (1 + k) - digamma (n + k + 1))))
      (whittakerW κ (n / 2) z -
        exp (-z / 2) * z ^ (((n : ℂ) + 1) / 2) / Gamma ((n + 1) / 2 - κ) *
          ∑ k ∈ Icc 1 n, (k - 1)! * (ascPochhammer ℂ (n - k)).eval ((1 - n) / 2 + κ + k) /
            (n - k)! / z ^ k) := by
  have h : exp ((n + 1) / 2 * log z) = z ^ (((n : ℂ) + 1) / 2) := by
    rw [cpow_def_of_ne_zero hz, mul_comm]
  simpa only [exp_log hz, whittakerWLog_log _ _ hz, h] using
    hasSum_whittakerWLog_natCast_div_two n hκ (log z)

/-- On the logarithmic plane, for every natural `m` and all complex `μ` and `w`,
`W_{½+μ+m,μ}(e^w) = (-1)ᵐ e^{-e^w/2} e^{(½+μ)w} ∑_{k ≤ m} C(m, k) (1 + 2μ + k)ₘ₋ₖ (-e^w)ᵏ`. -/
theorem whittakerWLog_half_add_add_natCast (m : ℕ) (μ w : ℂ) :
    whittakerWLog (1 / 2 + μ + m) μ w = (-1) ^ m * exp (-exp w / 2) * exp ((1 / 2 + μ) * w) *
      ∑ k ∈ range (m + 1),
        (m.choose k : ℂ) * (ascPochhammer ℂ (m - k)).eval (1 + 2 * μ + k) * (-exp w) ^ k := by
  rw [whittakerWLog_def, show 1 / 2 + μ - (1 / 2 + μ + m) = -(m : ℂ) by ring,
    kummerULog_neg_natCast_left]
  ring

/-- **The polynomial case of Whittaker's `W`**: for every natural `m`, every complex `μ` and
`z ≠ 0`, `W_{½+μ+m,μ}(z) = (-1)ᵐ e^{-z/2} z^{½+μ} ∑_{k ≤ m} C(m, k) (1 + 2μ + k)ₘ₋ₖ (-z)ᵏ`.
DLMF 13.14.9 is the case `μ = n / 2`, and `μ = -n / 2` through `Complex.whittakerW_neg`. -/
theorem whittakerW_half_add_add_natCast (m : ℕ) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (1 / 2 + μ + m) μ z = (-1) ^ m * exp (-z / 2) * z ^ (1 / 2 + μ) *
      ∑ k ∈ range (m + 1),
        (m.choose k : ℂ) * (ascPochhammer ℂ (m - k)).eval (1 + 2 * μ + k) * (-z) ^ k := by
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_half_add_add_natCast, exp_log hz,
    cpow_def_of_ne_zero hz, mul_comm (log z)]

end Complex
