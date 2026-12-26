/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Poles
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Associated Legendre functions of integer order

For `m : ℕ` and every complex degree `ν`, the associated Legendre functions of the first kind of
orders `m` and `-m` are proportional:
`(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)` (DLMF 14.9.13 written without Gamma functions), where
`(x)_k` is the Pochhammer polynomial `ascPochhammer`. The polynomial `(ν - m + 1)_{2m}` is the
quotient `Γ(ν + m + 1) / Γ(ν - m + 1)` wherever both Gamma values are finite, so the identity holds
for every `ν`, including the zeros `ν ∈ {m - 1, m - 2, …, -m}` of the polynomial, where `P^m_ν`
vanishes. It holds at every `z`, with the junk values of `Complex.associatedLegendreP` off the cut
plane `ℂ \ (-∞, 1]` on both sides.

## Main results

* `Complex.associatedLegendreP_neg_nat_order`: `(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)`.

## Implementation notes

At the order `μ = m ≥ 1` the lower parameter `1 - μ` of `𝐅(ν + 1, -ν; 1 - μ; ·)` is a nonpositive
integer, and DLMF 15.2.3_5 (`Complex.regularizedGaussHypergeometric_neg_natCast_lower`) followed
by Euler's transformation (`Complex.regularizedGaussHypergeometric_euler`) turns it into
`(ν + 1)_m (-ν)_m (w / (1 - w))^m 𝐅(ν + 1, -ν; 1 + m; w)` with `w = (1 - z) / 2`; the factor
`w / (1 - w)` is `-((z + 1) / (z - 1))⁻¹`, which converts the power `((z + 1) / (z - 1))^{m/2}` of
`P^m_ν` into the power `((z + 1) / (z - 1))^{-m/2}` of `P^{-m}_ν`.

B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), proves the same relation on the
cut plane in `DLMF/Legendre/QAdditionTools.lean` (`SecondKindAddition.associatedP_nat_eq`), by
continuation in the degree from DLMF 14.9.13; the direct proof here is independent of it.

## References

* NIST Digital Library of Mathematical Functions, 14.9.13, <https://dlmf.nist.gov/14.9>, and
  15.2.3_5, 15.8.1.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, §15.1, p. 185.
-/

public section

namespace Complex

/-- At the lower parameter `1 - (j + 1)`, the function `𝐅(ν + 1, -ν; ·; w)` of the Legendre
functions is `(ν + 1)_{j+1} (-ν)_{j+1} (w / (1 - w))^{j+1} 𝐅(ν + 1, -ν; j + 2; w)`. -/
private theorem regularizedGaussHypergeometric_legendre_one_sub_natCast (ν w : ℂ) (j : ℕ) :
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - ↑(j + 1)) w =
      (ascPochhammer ℂ (j + 1)).eval (ν + 1) * (ascPochhammer ℂ (j + 1)).eval (-ν) *
        (w / (1 - w)) ^ (j + 1) *
          regularizedGaussHypergeometric (ν + 1) (-ν) (1 + ↑(j + 1)) w := by
  have hc : (1 : ℂ) - ↑(j + 1) = -(j : ℂ) := by push_cast; ring
  have he : (j : ℂ) + 2 - (ν + 1 + j + 1) - (-ν + j + 1) = -((j + 1 : ℕ) : ℂ) := by
    push_cast; ring
  have ha : (j : ℂ) + 2 - (ν + 1 + j + 1) = -ν := by ring
  have hb : (j : ℂ) + 2 - (-ν + j + 1) = ν + 1 := by ring
  have h2 : (j : ℂ) + 2 = ((j + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hc, regularizedGaussHypergeometric_neg_natCast_lower, gaussHypergeometric_def,
    regularizedGaussHypergeometric_euler, he, ha, hb, regularizedGaussHypergeometric_comm (-ν),
    h2, Gamma_nat_eq_factorial, cpow_neg, cpow_natCast, add_comm (1 : ℂ), div_pow]
  have hf : ((j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Negative integer order** (DLMF 14.9.13, without Gamma functions): for `m : ℕ`,
`(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)` for every complex `ν` and `z`, where `(x)_k` is the
Pochhammer polynomial. Off the cut plane `ℂ \ (-∞, 1]` both sides are junk values. -/
theorem associatedLegendreP_neg_nat_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) * associatedLegendreP ν (-m) z =
      associatedLegendreP ν m z := by
  cases m with
  | zero => simp
  | succ j =>
    set q : ℂ := (z + 1) / (z - 1) with hq
    have hwq : (1 - z) / 2 / (1 - (1 - z) / 2) = -q⁻¹ := by
      rw [show 1 - (1 - z) / 2 = (1 + z) / 2 by ring, div_div_div_cancel_right₀ two_ne_zero, hq,
        inv_div, ← neg_div, neg_sub, add_comm 1 z]
    -- the powers: `q^{m/2} (-q⁻¹)^m = (-1)^m q^{-m/2}`
    have hpow : q ^ ((↑(j + 1) : ℂ) / 2) * (-q⁻¹) ^ (j + 1) =
        (-1) ^ (j + 1) * q ^ (-(↑(j + 1) : ℂ) / 2) := by
      rcases eq_or_ne q 0 with h0 | h0
      · have hm : (↑(j + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.succ_ne_zero
        rw [h0, zero_cpow (div_ne_zero hm two_ne_zero),
          zero_cpow (div_ne_zero (neg_ne_zero.mpr hm) two_ne_zero), zero_mul, mul_zero]
      · rw [show ((↑(j + 1) : ℂ) / 2) = (↑(j + 1) : ℂ) + -(↑(j + 1) : ℂ) / 2 by ring,
          cpow_add _ _ h0, cpow_natCast, neg_pow, inv_pow]
        field_simp
    -- the coefficients: `(ν + 1)_m (-ν)_m = (-1)^m (ν - m + 1)_{2m}`
    have hpoch : (ascPochhammer ℂ (j + 1)).eval (ν + 1) * (ascPochhammer ℂ (j + 1)).eval (-ν) =
        (-1) ^ (j + 1) * (ascPochhammer ℂ (2 * (j + 1))).eval (ν - ↑(j + 1) + 1) := by
      rw [two_mul, TauCeti.ascPochhammer_add_eval (ν - ↑(j + 1) + 1),
        show ν - ↑(j + 1) + 1 + ↑(j + 1) = ν + 1 by ring, ascPochhammer_eval_neg_eq_descPochhammer,
        descPochhammer_eval_eq_ascPochhammer]
      ring
    rw [associatedLegendreP_def, associatedLegendreP_def,
      regularizedGaussHypergeometric_legendre_one_sub_natCast, hwq, sub_neg_eq_add]
    have hsign : ((-1 : ℂ) ^ (j + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    linear_combination (-regularizedGaussHypergeometric (ν + 1) (-ν) (1 + ↑(j + 1))
      ((1 - z) / 2)) * ((ascPochhammer ℂ (j + 1)).eval (ν + 1) *
        (ascPochhammer ℂ (j + 1)).eval (-ν) * hpow + (-1) ^ (j + 1) *
          q ^ (-(↑(j + 1) : ℂ) / 2) * hpoch +
            q ^ (-(↑(j + 1) : ℂ) / 2) * (ascPochhammer ℂ (2 * (j + 1))).eval (ν - ↑(j + 1) + 1) *
              hsign)

end Complex
