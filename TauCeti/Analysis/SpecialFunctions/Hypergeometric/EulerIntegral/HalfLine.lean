/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Euler's integral over the half-line

The substitution `t = s / (1 + s)` carries Euler's integral over `[0, 1]` (DLMF 15.6.1) to an
integral over `(0, ∞)`:

`∫₀¹ t^{b - 1} (1 - t)^{c - b - 1} (1 - z t)^{-a} dt`
`= ∫₀^∞ s^{b - 1} (s + 1)^{a - c} (s - z s + 1)^{-a} ds`,

with principal powers on both sides. Since `s + 1 > 0` is real for `s > 0`, each power of a
quotient by `s + 1` splits into a quotient of powers, so the identity holds for all complex `a`,
`b`, `c` and `z`, as an identity of totalized integrals, and one side is integrable exactly when
the other is. Normalized by `Γ(b) Γ(c - b)`, it expresses `Complex.eulerIntegral` as the half-line
integral of DLMF 15.6.2_5. For `0 < re b < re c` and `1 - z ∈ slitPlane` the half-line integrand
is integrable; there Euler's integral represents the regularized Gauss function `𝐅(a, b; c; z)`,
which on the unit disk is `Complex.regularizedGaussHGFun_eq_eulerIntegral`.

## Main results

* `Complex.integral_Ioi_halfLineEulerIntegrand`: the half-line integral equals Euler's integral
  over `[0, 1]`, for all parameters.
* `Complex.integrableOn_Ioi_halfLineEulerIntegrand_iff`: the half-line integrand is integrable
  exactly when Euler's integrand is integrable on `[0, 1]`.
* `Complex.integrableOn_Ioi_halfLineEulerIntegrand`: integrability for `0 < re b < re c` and
  `1 - z ∈ slitPlane`.
* `Complex.eulerIntegral_eq_integral_Ioi`: `eulerIntegral a b c z` is
  `(Γ(b) Γ(c - b))⁻¹ ∫₀^∞ s^{b - 1} (s + 1)^{a - c} (s - z s + 1)^{-a} ds` (DLMF 15.6.2_5).

## References

* NIST Digital Library of Mathematical Functions, §15.6 (equations 15.6.1 and 15.6.2_5),
  <https://dlmf.nist.gov/15.6>.
-/

public section

open Set MeasureTheory

namespace Complex

/-- On `(0, 1)`, the half-line integrand at `u / (1 - u)`, times the Jacobian `(1 - u)⁻²` of the
substitution, is Euler's integrand at `u`. -/
private theorem jacobian_smul_halfLineEulerIntegrand (a b c z : ℂ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((1 - u) ^ 2)⁻¹ • (((u / (1 - u) : ℝ) : ℂ) ^ (b - 1) * ((u / (1 - u) : ℝ) + 1 : ℂ) ^ (a - c) *
        ((u / (1 - u) : ℝ) - z * (u / (1 - u) : ℝ) + 1 : ℂ) ^ (-a)) =
      (u : ℂ) ^ (b - 1) * (1 - (u : ℂ)) ^ (c - b - 1) * (1 - z * u) ^ (-a) := by
  have hr : 0 < 1 - u := sub_pos.mpr hu.2
  set r : ℝ := 1 - u with hr_def
  have hrC : (r : ℂ) = 1 - (u : ℂ) := by simp [hr_def]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hv : ((u / r : ℝ) : ℂ) = (u : ℂ) / r := by push_cast; rfl
  -- the three bases are quotients by the positive real `r = 1 - u`
  have hv1 : (u : ℂ) / r + 1 = 1 / r := by field_simp; rw [hrC]; ring
  have hv2 : (u : ℂ) / r - z * (u / r) + 1 = (1 - z * u) / r := by
    field_simp; rw [hrC]; ring
  rw [hv, hv1, hv2, TauCeti.div_ofReal_cpow hr.le, TauCeti.div_ofReal_cpow hr.le,
    TauCeti.div_ofReal_cpow hr.le, one_cpow, ← hrC, real_smul]
  -- collect the powers of `r`: their exponents sum to `c - b - 1`
  have hpow : (r : ℂ) ^ (c - b - 1) * (r : ℂ) ^ (b - 1) * (r : ℂ) ^ (a - c) * (r : ℂ) ^ (-a) =
      ((r : ℂ) ^ 2)⁻¹ := by
    rw [← cpow_add _ _ hr0, ← cpow_add _ _ hr0, ← cpow_add _ _ hr0,
      show c - b - 1 + (b - 1) + (a - c) + -a = -(2 : ℕ) by push_cast; ring, cpow_neg,
      cpow_natCast]
  have hne (w : ℂ) : (r : ℂ) ^ w ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hr0)
  push_cast
  rw [← hpow]
  field_simp [hne]

/-- **Euler's integral over the half-line.** For all complex `a`, `b`, `c` and `z`, the
substitution `t = s / (1 + s)` identifies the integral of `s^{b - 1} (s + 1)^{a - c}
(s - z s + 1)^{-a}` over `(0, ∞)` with Euler's integral of `t^{b - 1} (1 - t)^{c - b - 1}
(1 - z t)^{-a}` over `[0, 1]`, as totalized integrals. -/
theorem integral_Ioi_halfLineEulerIntegrand (a b c z : ℂ) :
    ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) * ((s : ℂ) - z * s + 1) ^ (-a) =
      ∫ t : ℝ in 0..1, (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a) := by
  have h := TauCeti.integral_Ioi_eq_integral_div_one_sub (fun s : ℝ ↦
    (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) * ((s : ℂ) - z * s + 1) ^ (-a)) zero_lt_one
  rw [zero_div, setIntegral_congr_fun measurableSet_Ioo
    (fun u hu ↦ jacobian_smul_halfLineEulerIntegrand a b c z hu)] at h
  rw [h, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The half-line integrand of Euler's integral is integrable on `(0, ∞)` exactly when Euler's
integrand is integrable on `[0, 1]`, for all complex `a`, `b`, `c` and `z`. -/
theorem integrableOn_Ioi_halfLineEulerIntegrand_iff (a b c z : ℂ) :
    IntegrableOn (fun s : ℝ ↦
        (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) * ((s : ℂ) - z * s + 1) ^ (-a)) (Ioi 0) ↔
      IntervalIntegrable (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - z * t) ^ (-a)) volume 0 1 := by
  have h := TauCeti.integrableOn_Ioi_iff_integrableOn_div_one_sub (fun s : ℝ ↦
    (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) * ((s : ℂ) - z * s + 1) ^ (-a)) zero_lt_one
  rw [zero_div, integrableOn_congr_fun
    (fun u hu ↦ jacobian_smul_halfLineEulerIntegrand a b c z hu) measurableSet_Ioo] at h
  rw [h, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo]

/-- The half-line integrand of Euler's integral is integrable on `(0, ∞)` when
`0 < re b < re c` and `1 - z` lies in the slit plane. -/
theorem integrableOn_Ioi_halfLineEulerIntegrand (a : ℂ) {b c z : ℂ} (hb : 0 < b.re)
    (hcb : b.re < c.re) (hz : 1 - z ∈ slitPlane) :
    IntegrableOn (fun s : ℝ ↦
      (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) * ((s : ℂ) - z * s + 1) ^ (-a)) (Ioi 0) :=
  (integrableOn_Ioi_halfLineEulerIntegrand_iff a b c z).mpr
    (intervalIntegrable_eulerIntegrand a hb hcb hz)

/-- **Euler's integral as a half-line integral** (DLMF 15.6.2_5). For all complex `a`, `b`, `c`
and `z`,
`eulerIntegral a b c z = (Γ(b) Γ(c - b))⁻¹ ∫₀^∞ s^{b - 1} (s + 1)^{a - c} (s - z s + 1)^{-a} ds`.
Where `0 < re b < re c` and `1 - z ∈ slitPlane` the integral converges
(`Complex.integrableOn_Ioi_halfLineEulerIntegrand`). -/
theorem eulerIntegral_eq_integral_Ioi (a b c z : ℂ) :
    eulerIntegral a b c z = (Gamma b * Gamma (c - b))⁻¹ *
      ∫ s : ℝ in Ioi 0, (s : ℂ) ^ (b - 1) * ((s : ℂ) + 1) ^ (a - c) *
        ((s : ℂ) - z * s + 1) ^ (-a) := by
  rw [integral_Ioi_halfLineEulerIntegrand, eulerIntegral_def]

end Complex
