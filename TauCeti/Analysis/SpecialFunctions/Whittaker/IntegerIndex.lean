/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Logarithmic

/-!
# The Whittaker function `W_{κ,μ}` at `μ = ±n/2`

Whittaker's function is `W_{κ,μ}(z) = e^{-z/2} z^{½+μ} U(½ + μ - κ, 1 + 2μ, z)`. When `2μ` is an
integer `±n`, the connection formula expressing `W_{κ,μ}` through `M_{κ,μ}` and `M_{κ,-μ}` breaks
down, since those two are then undefined or proportional. The expansion of `W_{κ,±n/2}` at the
origin is instead read off from that of Tricomi's function at `b = n + 1`. If `κ - (n + 1) / 2` is
not a natural number, it is a logarithmic series plus a finite sum of negative powers of `z` (DLMF
13.14.8). For `(n + 1) / 2 - κ ∈ {1, …, n}` the factor `1 / Γ((1 - n) / 2 - κ)` is zero, so the
logarithmic series vanishes and only the finite sum is left. If `κ - (n + 1) / 2 = m` is a natural
number, then `W_{κ,±n/2}` is `e^{-z/2} z^{(n+1)/2}` times a polynomial of degree `m` (DLMF
13.14.9). That case holds for every complex `μ` in place of `n / 2`, and is
`Complex.whittakerW_half_add_add_natCast`.

The statements are for `μ = n / 2`. They apply to `μ = -n / 2` through the symmetry
`Complex.whittakerW_neg`, `Complex.whittakerWLog_neg`.

## Main results

* `Complex.hasSum_whittakerWLog_natCast_div_two`, `Complex.hasSum_whittakerW_natCast_div_two`:
  DLMF 13.14.8 on the logarithmic plane, and on the principal branch for `z ≠ 0`.

## References

* NIST Digital Library of Mathematical Functions, 13.14.8, <https://dlmf.nist.gov/13.14.E8>.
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

end Complex
