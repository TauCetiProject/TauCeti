/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The incomplete beta function as a hypergeometric function

For `a > 0` the incomplete beta function `B_x(a, b) = ∫₀ˣ t^{a−1} (1 − t)^{b−1} dt` is, up to an
elementary factor, a Gauss hypergeometric function in each of the forms

* `B_x(a, b) = x^a / a · ₂F₁(a, 1 − b; a + 1; x)` (DLMF 8.17.7);
* `B_x(a, b) = x^a (1 − x)^b / a · ₂F₁(a + b, 1; a + 1; x)` (DLMF 8.17.8);
* `B_x(a, b) = x^a (1 − x)^{b−1} / a · ₂F₁(1, 1 − b; a + 1; x / (x − 1))` (DLMF 8.17.9).

The first is the binomial series of `(1 − t)^{b−1}` integrated term by term against `t^{a−1}`. The
other two follow by Euler's and Pfaff's transformations of `₂F₁`.

Mathlib's `₂F₁` is the sum of the hypergeometric series, so the first two are stated for `|x| < 1`
and the third for `−1 < x < 1/2`, where also `|x / (x − 1)| < 1`. No condition on the real
parameter `b` is needed. All three remain true at `a = 0`, where both sides are `0`. For `x ≠ 0`
the integrand is not integrable at `0`, so the totalized integral is `0`, and `x / 0 = 0`; for
`x = 0` the integration interval is degenerate, so the integral is `0` as well. For `x < 0` the
powers `t^{a−1}` and `x^a` are Mathlib's real powers of negative numbers.

## Main results

* `TauCeti.incompleteBeta_eq_hypergeometric`: DLMF 8.17.7.
* `TauCeti.incompleteBeta_eq_hypergeometric_euler`: DLMF 8.17.8.
* `TauCeti.incompleteBeta_eq_hypergeometric_pfaff`: DLMF 8.17.9.

## References

* NIST Digital Library of Mathematical Functions, §8.17(ii), <https://dlmf.nist.gov/8.17.ii>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.3, equation (11.34), p. 289.

The statements of the second and third form, and their derivation from the first by Euler's and
Pfaff's transformations, follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/IncompleteGamma/Beta.lean`
(`incompleteBeta_hypergeometric_euler`, `incompleteBeta_hypergeometric_pfaff`), where the first
form is the definition of the incomplete beta function.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {a x : ℝ}

/-- The binomial series of `(1 - t) ^ (b - 1)` integrated term by term against `t ^ (a - 1)`:
`B_x(a, b) = ∑ₙ (1 - b)ₙ / n! ∫₀ˣ t ^ (a - 1) tⁿ dt`. -/
private theorem hasSum_multichoose_mul_integral_rpow_mul_pow (ha : 0 < a) (b : ℝ)
    (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.multichoose (1 - b) n * ∫ t in (0 : ℝ)..x, t ^ (a - 1) * t ^ n)
      (incompleteBeta a b x) := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h := IntervalIntegrable.hasSum_integral_pow_mul (g := fun t => ((t ^ (a - 1) : ℝ) : ℂ))
    ⟨hw.1.ofReal, hw.2.ofReal⟩ continuousOn_id
    (c := fun n => ((Ring.multichoose (1 - b) n : ℝ) : ℂ)) id
    (f := fun t => (((1 - t) ^ (b - 1) : ℝ) : ℂ)) fun t ht => by
      have ht1 : |t| < 1 := (by simpa using abs_sub_left_of_mem_uIcc ht : |t| ≤ |x|).trans_lt hx
      have h := hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 - b) ht1
      rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.1 ht1).2]), neg_sub] at h
      simpa only [id, Complex.ofReal_mul, Complex.ofReal_pow] using Complex.hasSum_ofReal.2 h
  rw [incompleteBeta_def]
  refine Complex.hasSum_ofReal.1 ?_
  simp only [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, Complex.ofReal_pow]
  simpa only [id_eq, mul_comm (_ ^ _ : ℂ)] using h

/-- **The incomplete beta function as a hypergeometric function** (DLMF 8.17.7):
`B_x(a, b) = x ^ a / a * ₂F₁(a, 1 - b; a + 1; x)` for `0 ≤ a`, real `b` and `|x| < 1`. At `a = 0`
both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric (ha : 0 ≤ a) (b : ℝ) (hx : |x| < 1) :
    incompleteBeta a b x = x ^ a / a * ₂F₁ a (1 - b) (a + 1) x := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [incompleteBeta_zero_left, div_zero, zero_mul]
  refine (hasSum_multichoose_mul_integral_rpow_mul_pow ha b hx).unique
    (((hasSum_ordinaryHypergeometric a (1 - b) (a + 1)
      (by rwa [Real.norm_eq_abs])).mul_left (x ^ a / a)).congr_fun fun n => ?_)
  have hn : a + n ≠ 0 := by positivity
  rw [integral_rpow_sub_one_mul_pow n (by positivity),
    ordinaryHypergeometricCoefficient_self_add_one (a := a) (n := n)
      (fun k _ => Real.ne_neg_natCast_of_pos ha k), smul_eq_mul]
  field_simp

/-- **The incomplete beta function after Euler's transformation** (DLMF 8.17.8):
`B_x(a, b) = x ^ a * (1 - x) ^ b / a * ₂F₁(a + b, 1; a + 1; x)` for `0 ≤ a`, real `b` and `|x| < 1`.
At `a = 0` both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric_euler (ha : 0 ≤ a) (b : ℝ) (hx : |x| < 1) :
    incompleteBeta a b x = x ^ a * (1 - x) ^ b / a * ₂F₁ (a + b) 1 (a + 1) x := by
  have h₁ : a + 1 - a - (1 - b) = b := by ring
  have h₂ : a + 1 - a = 1 := by ring
  have h₃ : a + 1 - (1 - b) = a + b := by ring
  rw [incompleteBeta_eq_hypergeometric ha b hx, Real.ordinaryHypergeometric_euler _ _
    (Real.ne_neg_natCast_of_pos (by linarith)) hx, h₁, h₂, h₃, ordinaryHypergeometric_symm]
  ring

/-- **The incomplete beta function after Pfaff's transformation** (DLMF 8.17.9):
`B_x(a, b) = x ^ a * (1 - x) ^ (b - 1) / a * ₂F₁(1, 1 - b; a + 1; x / (x - 1))` for `0 ≤ a`, real
`b` and `-1 < x < 1 / 2`. At `a = 0` both sides are `0`. -/
theorem incompleteBeta_eq_hypergeometric_pfaff (ha : 0 ≤ a) (b : ℝ) (hx : -1 < x)
    (hx' : x < 1 / 2) :
    incompleteBeta a b x =
      x ^ a * (1 - x) ^ (b - 1) / a * ₂F₁ 1 (1 - b) (a + 1) (x / (x - 1)) := by
  have h₁ : a + 1 - a = 1 := by ring
  rw [incompleteBeta_eq_hypergeometric ha b (abs_lt.2 ⟨hx, by linarith⟩),
    ordinaryHypergeometric_symm, Real.ordinaryHypergeometric_pfaff _ _
      (Real.ne_neg_natCast_of_pos (by linarith)) hx hx', h₁, neg_sub,
    ordinaryHypergeometric_symm 1]
  ring

end TauCeti
