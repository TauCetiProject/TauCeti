/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Elementary.Basic

/-!
# The Beta integral with a shifted denominator

For `Re a > 0`, `Re b > 0` and `z` off the cut `(-∞, 0]` (DLMF 5.12.4),

```text
∫₀¹ t^{a−1} (1 − t)^{b−1} (t + z)^{−a−b} dt = Γ(a) Γ(b) / Γ(a + b) (1 + z)^{−a} z^{−b},
```

with principal powers.

With `(t + z)^{−a−b} = z^{−a−b} (1 + t/z)^{−a−b}` the left side is Euler's integral for the
hypergeometric function `₂F₁(a + b, a; a + b; −1/z)`, which has an upper parameter equal to the
lower one and is the elementary function `(1 + 1/z)^{−a}`.

## Main results

* `Complex.intervalIntegrable_beta_div_add_cpow`: convergence for any denominator exponent.
* `Complex.integral_beta_div_add_cpow`: DLMF 5.12.4.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999.
* NIST *Digital Library of Mathematical Functions*, 5.12.4, <https://dlmf.nist.gov/5.12>.
-/

public section

open MeasureTheory

namespace Complex

variable {a b z : ℂ}

/-- Up to the constant `z^{−c}`, the integrand is that of Euler's integral for the
hypergeometric function with parameters `c`, `a`, `a + b` at `−1/z`. -/
private theorem beta_div_add_cpow_eq (c : ℂ) (hz : z ∈ slitPlane) (t : ℝ) :
    (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1) / (t + z) ^ c =
      z ^ (-c) * ((t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (a + b - a - 1) *
        (1 - -z⁻¹ * t) ^ (-c)) := by
  have h : z ^ c ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero hz]
  rw [neg_mul, sub_neg_eq_add, ← div_eq_inv_mul, one_add_ofReal_div_cpow hz, neg_neg,
    add_sub_cancel_left, cpow_neg, cpow_neg]
  field_simp

/-- For `Re a > 0`, `Re b > 0` and `z` in the slit plane, `t^{a−1} (1 − t)^{b−1} / (t + z)^c`
is integrable for every complex `c` on `[0, 1]`. -/
theorem intervalIntegrable_beta_div_add_cpow (ha : 0 < a.re) (hb : 0 < b.re)
    (c : ℂ) (hz : z ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ =>
      (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1) / (t + z) ^ c) volume 0 1 :=
  ((intervalIntegrable_eulerIntegrand c (c := a + b) ha (by simpa using hb)
    (z := -z⁻¹) (by simpa only [inv_neg] using
      one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane (z := -z) (by rwa [neg_neg]))).const_mul
        (z ^ (-c))).congr fun t _ =>
      (beta_div_add_cpow_eq c hz t).symm

/-- **DLMF 5.12.4**: for `Re a > 0`, `Re b > 0` and `z` in the slit plane,
`∫₀¹ t^{a−1} (1 − t)^{b−1} / (t + z)^{a+b} dt = Γ(a) Γ(b) / Γ(a + b) (1 + z)^{−a} z^{−b}`. -/
theorem integral_beta_div_add_cpow (ha : 0 < a.re) (hb : 0 < b.re) (hz : z ∈ slitPlane) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1) / (t + z) ^ (a + b) =
      Gamma a * Gamma b / Gamma (a + b) * (1 + z) ^ (-a) * z ^ (-b) := by
  have hz' : 1 - -z⁻¹ ∈ slitPlane := by
    simpa only [inv_neg] using
      one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane (z := -z) (by rwa [neg_neg])
  have h : a.re < (a + b).re := by simpa using hb
  have hE := (regularizedGaussHypergeometric_eq_eulerIntegral hz' ha h).symm.trans
    (regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma (a + b) a hz')
  have hpow := one_add_ofReal_div_cpow hz 1 (-a)
  rw [ofReal_one, one_div, ← sub_neg_eq_add, neg_neg] at hpow
  rw [eulerIntegral_def, add_sub_cancel_left, hpow, inv_mul_eq_iff_eq_mul₀
    (mul_ne_zero (Gamma_ne_zero_of_re_pos ha) (Gamma_ne_zero_of_re_pos hb))] at hE
  simp only [beta_div_add_cpow_eq (a + b) hz]
  rw [intervalIntegral.integral_const_mul, add_sub_cancel_left, hE, neg_add,
    cpow_add _ _ (slitPlane_ne_zero hz), cpow_neg z a]
  field_simp [cpow_eq_zero_iff, slitPlane_ne_zero hz]

end Complex
