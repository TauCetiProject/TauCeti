/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Hermite.Laplace.Continuation
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The rotational addition theorem for Weber's function `U`

For complex `a` and `x`, real `y` and a real angle `t` with `|t| < π/4`,

`U(a, x cos t + y sin t) = (cos t)^{−a−½} e^{(x sin t − y cos t)²/4}
  ∑_{m≥0} (−1)ᵐ (a+½)_m/m! (tan t)ᵐ U(a+m, x) U(−m−½, y)`,

which is DLMF 12.13.5 with the factor `(cos t)^{−a−½}`, absent from the displayed DLMF formula and
required by it: at `a = −3/2` and `y = 0` the identity reads
`U(−3/2, x cos t) = cos t · e^{(x sin t)²/4} U(−3/2, x)`, with `U(−3/2, z) = z e^{−z²/4}`.

At the endpoints `t = ± π/4` the series converges absolutely when `0 < Re x`, when `0 ≤ Re x` and
`Re a < −½`, and when `a = −n − ½` with `n : ℕ`, where it is a finite sum. For all complex `a` and
`x` the endpoint identity holds in the sense of Abel: the series damped by `rᵐ` tends to the same
value as `r → 1⁻`. No convergence of the undamped endpoint series is claimed outside the three
cases.

The function `e^{z²/4} U(s − ½, z)` is entire in `s` and is, for `0 < Re s`, the normalized
Gaussian–Laplace integral of DLMF 12.5.1. The theorem is the rotational identity
`TauCeti.hasSum_ascPochhammer_mul_hermite_of_abs_le_one` for this function, at the ratio
`−tan t`, with the Hermite polynomials written as `U(−m−½, ·)`.

## Main results

* `TauCeti.hasSum_parabolicCylinderU_rotational_addition`: the identity for `|t| < π/4`.
* `TauCeti.hasSum_parabolicCylinderU_rotational_addition_of_abs_le`: the identity for
  `|t| ≤ π/4`, with the convergence conditions at the endpoints.
* `TauCeti.tendsto_tsum_parabolicCylinderU_rotational_addition`: the Abel limit for `|t| ≤ π/4`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.13](https://dlmf.nist.gov/12.13),
  equation 12.13.5.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.7, p. 333, which has the factor
  `(cos t)^{−a−½}`.
-/

public section

open Complex Filter MeasureTheory Polynomial Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### The normalized Laplace integral -/

/-- The entire continuation `e^{z²/4} U(s − ½, z)` in `s` of the normalized Gaussian–Laplace
integral. -/
private noncomputable def normalizedU (s z : ℂ) : ℂ :=
  cexp (z ^ 2 / 4) * parabolicCylinderU (s - 1 / 2) z

private theorem differentiable_normalizedU_left (z : ℂ) :
    Differentiable ℂ fun s => normalizedU s z :=
  ((differentiable_parabolicCylinderU_left z).comp
    (differentiable_id.sub_const (1 / 2))).const_mul _

private theorem differentiable_normalizedU (s : ℂ) : Differentiable ℂ (normalizedU s) :=
  (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (z ^ 2 / 4)).mul
    (differentiable_parabolicCylinderU _)

private theorem normalizedU_eq_integral (s : ℂ) (hs : 0 < s.re) (z : ℂ) :
    normalizedU s z = (Gamma s)⁻¹ *
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - z * u) := by
  have hs' : -1 / 2 < (s - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have he : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  rw [normalizedU, parabolicCylinderU_eq_integral hs', show s - 1 / 2 - 1 / 2 = s - 1 by ring,
    add_sub_cancel]
  linear_combination (Gamma s)⁻¹ *
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - z * u)) * he

/-! ### Change of variables from the ratio to the angle -/

/-- The factor between the terms of the rotational addition theorem and those of the normalized
Laplace–Hermite series. -/
private noncomputable def rotationFactor (a x : ℂ) (y t : ℝ) : ℂ :=
  (Real.cos t : ℂ) ^ (-a - 1 / 2) * cexp (-(x * Real.cos t + y * Real.sin t) ^ 2 / 4)

private theorem rotationFactor_mul_term (a x : ℂ) (y t : ℝ) (m : ℕ) :
    rotationFactor a x y t *
        (((-Real.tan t : ℝ) : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          (ascPochhammer ℂ m).eval (a + 1 / 2) * normalizedU (a + 1 / 2 + m) x) =
      (Real.cos t : ℂ) ^ (-a - 1 / 2) *
        cexp ((x * Real.sin t - y * Real.cos t) ^ 2 / 4) *
        (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (a + 1 / 2) / (m ! : ℂ) *
        (Real.tan t : ℂ) ^ m * parabolicCylinderU (a + m) x *
        parabolicCylinderU (-(m : ℂ) - 1 / 2) y := by
  have hcs : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have he : cexp ((x * Real.sin t - y * Real.cos t) ^ 2 / 4) * cexp (-(y : ℂ) ^ 2 / 4) =
      cexp (-(x * Real.cos t + y * Real.sin t) ^ 2 / 4) * cexp (x ^ 2 / 4) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (x ^ 2 + (y : ℂ) ^ 2) / 4 * hcs
  rw [parabolicCylinderU_neg_natCast_sub_one_half, rotationFactor, normalizedU,
    show a + 1 / 2 + m - 1 / 2 = a + m by ring, ofReal_neg, neg_pow]
  linear_combination -((Real.cos t : ℂ) ^ (-a - 1 / 2) * (-1 : ℂ) ^ m *
    (ascPochhammer ℂ m).eval (a + 1 / 2) / (m ! : ℂ) * (Real.tan t : ℂ) ^ m *
    parabolicCylinderU (a + m) x * aeval (y : ℂ) (hermite m)) * he

private theorem rotationFactor_mul_value (a x : ℂ) (y : ℝ) {t : ℝ} (ht : 0 < Real.cos t) :
    rotationFactor a x y t *
        ((Real.sqrt (1 + (-Real.tan t) ^ 2) : ℂ) ^ (-(a + 1 / 2)) *
          normalizedU (a + 1 / 2)
            ((x - (-Real.tan t : ℝ) * y) / Real.sqrt (1 + (-Real.tan t) ^ 2))) =
      parabolicCylinderU a (x * Real.cos t + y * Real.sin t) := by
  have hc : (Real.cos t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hsqrt : (Real.sqrt (1 + (-Real.tan t) ^ 2) : ℂ) = (Real.cos t : ℂ)⁻¹ := by
    rw [neg_sq, ← Real.inv_sqrt_one_add_tan_sq ht, ofReal_inv, inv_inv]
  have harg : (x - (-Real.tan t : ℝ) * y) / (Real.cos t : ℂ)⁻¹ =
      x * Real.cos t + y * Real.sin t := by
    rw [← Real.tan_mul_cos ht.ne', div_inv_eq_mul]
    push_cast
    ring
  have hpow : (Real.cos t : ℂ) ^ (-a - 1 / 2) * (Real.cos t : ℂ)⁻¹ ^ (-(a + 1 / 2)) = 1 := by
    rw [inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne),
      show -(a + 1 / 2) = -a - 1 / 2 by ring,
      mul_inv_cancel₀ (cpow_ne_zero_iff.2 (Or.inl hc))]
  have he : cexp (-(x * Real.cos t + y * Real.sin t) ^ 2 / 4) *
      cexp ((x * Real.cos t + y * Real.sin t) ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  rw [hsqrt, harg, rotationFactor, normalizedU, add_sub_cancel_right]
  linear_combination parabolicCylinderU a (x * Real.cos t + y * Real.sin t) *
    (cexp (-(x * Real.cos t + y * Real.sin t) ^ 2 / 4) *
      cexp ((x * Real.cos t + y * Real.sin t) ^ 2 / 4)) * hpow +
    parabolicCylinderU a (x * Real.cos t + y * Real.sin t) * he

/-! ### The addition theorem -/

/-- **The rotational addition theorem on the closed angle range** (DLMF 12.13.5, with the factor
`(cos t)^{−a−½}`): for complex `a` and `x`, real `y` and `|t| ≤ π/4`,
`U(a, x cos t + y sin t) = (cos t)^{−a−½} e^{(x sin t − y cos t)²/4}
  ∑_m (−1)ᵐ (a+½)_m/m! (tan t)ᵐ U(a+m, x) U(−m−½, y)`.
The series converges absolutely for `|t| < π/4`; at `t = ± π/4` this is claimed when `0 < Re x`,
when `0 ≤ Re x` and `Re a < −½`, and when `a = −n − ½`, where the series is a finite sum. -/
theorem hasSum_parabolicCylinderU_rotational_addition_of_abs_le (a x : ℂ) (y : ℝ) {t : ℝ}
    (ht : |t| ≤ π / 4)
    (hconv : |t| < π / 4 ∨ (0 < x.re ∨ (0 ≤ x.re ∧ a.re < -1 / 2)) ∨
      ∃ n : ℕ, a = -(n : ℂ) - 1 / 2) :
    HasSum (fun m : ℕ => (Real.cos t : ℂ) ^ (-a - 1 / 2) *
      cexp ((x * Real.sin t - y * Real.cos t) ^ 2 / 4) *
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (a + 1 / 2) / (m ! : ℂ) *
      (Real.tan t : ℂ) ^ m * parabolicCylinderU (a + m) x *
      parabolicCylinderU (-(m : ℂ) - 1 / 2) y)
      (parabolicCylinderU a (x * Real.cos t + y * Real.sin t)) := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo (abs_lt.1 (ht.trans_lt (by linarith [Real.pi_pos])))
  have hle : |-Real.tan t| ≤ 1 := by rw [abs_neg]; exact Real.abs_tan_le_one ht
  have hlt (h : |t| < π / 4) : |-Real.tan t| < 1 := by rw [abs_neg]; exact Real.abs_tan_lt_one h
  have hre (h : a.re < -1 / 2) : (a + 1 / 2).re < 0 := by
    simp only [add_re, div_ofNat_re, one_re]
    linarith
  have h := (hasSum_ascPochhammer_mul_hermite_of_abs_le_one (a + 1 / 2) x y
    differentiable_normalizedU_left (differentiable_normalizedU _).continuous.continuousAt
    normalizedU_eq_integral hle (hconv.imp hlt (Or.imp (Or.imp_right (And.imp_right hre))
      fun ⟨n, hn⟩ => ⟨n, by rw [hn, sub_add_cancel]⟩))).mul_left (rotationFactor a x y t)
  simpa only [rotationFactor_mul_term, rotationFactor_mul_value a x y hcos] using h

/-- **The rotational addition theorem** (DLMF 12.13.5, with the factor `(cos t)^{−a−½}`): for
complex `a` and `x`, real `y` and `|t| < π/4`,
`U(a, x cos t + y sin t) = (cos t)^{−a−½} e^{(x sin t − y cos t)²/4}
  ∑_m (−1)ᵐ (a+½)_m/m! (tan t)ᵐ U(a+m, x) U(−m−½, y)`, the series converging absolutely. -/
theorem hasSum_parabolicCylinderU_rotational_addition (a x : ℂ) (y : ℝ) {t : ℝ}
    (ht : |t| < π / 4) :
    HasSum (fun m : ℕ => (Real.cos t : ℂ) ^ (-a - 1 / 2) *
      cexp ((x * Real.sin t - y * Real.cos t) ^ 2 / 4) *
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (a + 1 / 2) / (m ! : ℂ) *
      (Real.tan t : ℂ) ^ m * parabolicCylinderU (a + m) x *
      parabolicCylinderU (-(m : ℂ) - 1 / 2) y)
      (parabolicCylinderU a (x * Real.cos t + y * Real.sin t)) :=
  hasSum_parabolicCylinderU_rotational_addition_of_abs_le a x y ht.le (Or.inl ht)

/-- **The Abel form of the rotational addition theorem**: for all complex `a` and `x`, real `y`
and `|t| ≤ π/4`, the series of DLMF 12.13.5 with its `m`-th term multiplied by `rᵐ` tends to
`U(a, x cos t + y sin t)` as `r → 1⁻`. At `t = ± π/4` the undamped series may diverge. -/
theorem tendsto_tsum_parabolicCylinderU_rotational_addition (a x : ℂ) (y : ℝ) {t : ℝ}
    (ht : |t| ≤ π / 4) :
    Tendsto (fun r : ℝ => ∑' m : ℕ, (Real.cos t : ℂ) ^ (-a - 1 / 2) *
      cexp ((x * Real.sin t - y * Real.cos t) ^ 2 / 4) *
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (a + 1 / 2) / (m ! : ℂ) *
      (Real.tan t : ℂ) ^ m * parabolicCylinderU (a + m) x *
      parabolicCylinderU (-(m : ℂ) - 1 / 2) y * (r : ℂ) ^ m)
      (𝓝[<] 1) (𝓝 (parabolicCylinderU a (x * Real.cos t + y * Real.sin t))) := by
  have hcos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo (abs_lt.1 (ht.trans_lt (by linarith [Real.pi_pos])))
  have hle : |-Real.tan t| ≤ 1 := by rw [abs_neg]; exact Real.abs_tan_le_one ht
  have h := (tendsto_tsum_ascPochhammer_mul_hermite_nhdsLT_one (a + 1 / 2) x y
    differentiable_normalizedU_left (differentiable_normalizedU _).continuous.continuousAt
    normalizedU_eq_integral hle).const_mul (rotationFactor a x y t)
  simpa only [← tsum_mul_left, ← mul_assoc (rotationFactor a x y t) _ ((_ : ℂ) ^ _),
    rotationFactor_mul_term, rotationFactor_mul_value a x y hcos] using h

end TauCeti
