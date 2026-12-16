/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Reality, positivity and the cosine integral of the parabolic cylinder functions

Weber's functions `U(a, z)` and `V(a, z)` commute with complex conjugation in both variables, so
they are real for real `a` and `z`. For real `a ≥ −½` and real `x` the value `U(a, x)` is positive:
for `a > −½` the Laplace form DLMF 12.5.1 has a positive integrand, and `U(−½, x) = e^{−x²/4}`.
At `a = −3/2` positivity fails, since `U(−3/2, x) = x e^{−x²/4}`.

For `Re a < ½` and every complex `z`, `U` is also a cosine integral (DLMF 12.5.4),

`U(a, z) = √(2/π) e^{z²/4} ∫₀^∞ t^{−a−½} e^{−t²/2} cos(zt + π(a/2 + ¼)) dt`.

Splitting the cosine into exponentials gives the Laplace integrals of `U(−a, ± i z)`, and the
connection formula DLMF 12.2.18 combines them to `U(a, z)`.

## Main results

* `TauCeti.parabolicCylinderU_conj`, `TauCeti.parabolicCylinderV_conj`:
  `U(conj a, conj z) = conj U(a, z)`, and the same for `V`.
* `TauCeti.parabolicCylinderU_ofReal_im`, `TauCeti.parabolicCylinderV_ofReal_im`: `U(a, x)` and
  `V(a, x)` are real for real `a` and `x`.
* `TauCeti.parabolicCylinderU_ofReal_pos`: `U(a, x)` is real and positive for real `a ≥ −½` and
  real `x`.
* `TauCeti.integrableOn_cpow_mul_cexp_mul_cos`: the integrand of DLMF 12.5.4 is integrable on
  `(0, ∞)` for `Re a < ½`.
* `TauCeti.parabolicCylinderU_eq_integral_cos`: the cosine integral DLMF 12.5.4.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  equations 12.5.1 and 12.5.4.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.1, p. 325 (reality) and §8.1.4, p. 328
  (the cosine integral).
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §10.5,
  equation (10.5.5), p. 290.

The proof of the cosine integral is adapted from `hasIntegralAtTop_parabolicCylinderU_cos` in
`DLMF/ParabolicCylinder/Integrals/Representations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real

namespace TauCeti

/-! ### Conjugation and reality -/

/-- `2 ^ conj w = conj (2 ^ w)`, the case `r = 2` of `TauCeti.ofReal_cpow_conj`. -/
private theorem two_cpow_conj (w : ℂ) : (2 : ℂ) ^ conj w = conj ((2 : ℂ) ^ w) := by
  simpa using ofReal_cpow_conj (r := 2) zero_le_two w

/-- Weber's `U` commutes with complex conjugation: `U(conj a, conj z) = conj U(a, z)`. -/
theorem parabolicCylinderU_conj (a z : ℂ) :
    parabolicCylinderU (conj a) (conj z) = conj (parabolicCylinderU a z) := by
  simp only [parabolicCylinderU_def, map_sub, map_mul, map_inv₀, conj_ofReal, ← two_cpow_conj,
    ← Gamma_conj, parabolicCylinderEven_conj, parabolicCylinderOdd_conj, map_neg, map_add,
    map_div₀, map_one, map_ofNat]

/-- Weber's `V` commutes with complex conjugation: `V(conj a, conj z) = conj V(a, z)`. -/
theorem parabolicCylinderV_conj (a z : ℂ) :
    parabolicCylinderV (conj a) (conj z) = conj (parabolicCylinderV a z) := by
  simp only [parabolicCylinderV_def, map_sub, map_mul, map_inv₀, map_pow, conj_ofReal,
    ← two_cpow_conj, ← Gamma_conj, parabolicCylinderEven_conj, parabolicCylinderOdd_conj,
    map_add, map_div₀, map_one, map_ofNat]

/-- `U(a, x)` is real for real `a` and `x`. -/
@[simp]
theorem parabolicCylinderU_ofReal_im (a x : ℝ) : (parabolicCylinderU a x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← parabolicCylinderU_conj, conj_ofReal, conj_ofReal])

/-- `V(a, x)` is real for real `a` and `x`. -/
@[simp]
theorem parabolicCylinderV_ofReal_im (a x : ℝ) : (parabolicCylinderV a x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← parabolicCylinderV_conj, conj_ofReal, conj_ofReal])

/-! ### Positivity -/

/-- **Positivity of `U`**: for real `a ≥ −½` and real `x`, `U(a, x)` is real and positive. -/
theorem parabolicCylinderU_ofReal_pos {a : ℝ} (ha : -1 / 2 ≤ a) (x : ℝ) :
    (parabolicCylinderU a x).im = 0 ∧ 0 < (parabolicCylinderU a x).re := by
  refine ⟨parabolicCylinderU_ofReal_im a x, ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · have h : parabolicCylinderU ((-1 / 2 : ℝ) : ℂ) x = (Real.exp (-x ^ 2 / 4) : ℝ) := by
      push_cast
      exact parabolicCylinderU_neg_one_half x
    rw [h, ofReal_re]
    exact Real.exp_pos _
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t))
      (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi (by norm_num) (by linarith) x
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t (ht : 0 < t) =>
        ⟨(by positivity : t ^ (a - 1 / 2) * Real.exp _ ≠ 0), ht⟩)
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (by positivity : 0 ≤ t ^ (a - 1 / 2) * Real.exp _)
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - x * t) =
      ((∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [ofReal_mul, ofReal_cpow ht.le, ofReal_exp]
    push_cast
    ring_nf
  have h : parabolicCylinderU a x = ((Real.exp (-x ^ 2 / 4) / Real.Gamma (1 / 2 + a) *
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) : ℝ) : ℂ) := by
    rw [parabolicCylinderU_eq_integral (by simpa using ha), hI, ofReal_mul, ofReal_div,
      ← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [h, ofReal_re]
  have hΓ := Real.Gamma_pos_of_pos (s := 1 / 2 + a) (by linarith)
  positivity

/-! ### The cosine integral -/

/-- The Gaussian cosine integrand as a combination of the Laplace integrands of `U(−a, ∓ i z)`. -/
private theorem cpow_mul_cexp_mul_cos_eq (c z θ : ℂ) (t : ℝ) :
    (t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2) * cos (z * t + θ) =
      cexp (θ * I) / 2 * ((t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2 - -I * z * t)) +
        cexp (-θ * I) / 2 * ((t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2 - I * z * t)) := by
  have h₁ : cexp (θ * I) * cexp (-(t : ℂ) ^ 2 / 2 - -I * z * t) =
      cexp (-(t : ℂ) ^ 2 / 2) * cexp ((z * t + θ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  have h₂ : cexp (-θ * I) * cexp (-(t : ℂ) ^ 2 / 2 - I * z * t) =
      cexp (-(t : ℂ) ^ 2 / 2) * cexp (-(z * t + θ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [Complex.cos]
  linear_combination -(t : ℂ) ^ c / 2 * (h₁ + h₂)

private theorem integrableOn_laplace {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t))
      (Ioi 0) := by
  have h := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (s := -a + 1 / 2)
    (by norm_num) (by simp; linarith) z
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  ring_nf

/-- The integrand of DLMF 12.5.4 is integrable on `(0, ∞)` for `Re a < ½`, every complex `z` and
every phase `θ`. -/
theorem integrableOn_cpow_mul_cexp_mul_cos {a : ℂ} (ha : a.re < 1 / 2) (z θ : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2) *
      cos (z * t + θ)) (Ioi 0) := by
  simp only [cpow_mul_cexp_mul_cos_eq]
  exact ((integrableOn_laplace ha _).const_mul _).add ((integrableOn_laplace ha _).const_mul _)

/-- The Laplace integral of `U(−a, ε i z)` for a sign `ε = ± 1`. -/
private theorem integral_laplace {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) {w : ℂ}
    (hw : w ^ 2 = -z ^ 2) :
    cexp (z ^ 2 / 4) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - w * t) =
      Gamma (1 / 2 - a) * parabolicCylinderU (-a) w := by
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  rw [parabolicCylinderU_eq_integral (by simp; linarith), hw, neg_neg, ← sub_eq_add_neg,
    div_mul_eq_mul_div, mul_div_cancel₀ _ hΓ]

/-- **The cosine integral for `U`** (DLMF 12.5.4): for `Re a < ½` and every complex `z`,
`U(a, z) = √(2/π) e^{z²/4} ∫₀^∞ t^{−a−½} e^{−t²/2} cos(zt + π(a/2 + ¼)) dt`, the integral being
absolutely convergent (`TauCeti.integrableOn_cpow_mul_cexp_mul_cos`). -/
theorem parabolicCylinderU_eq_integral_cos {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    parabolicCylinderU a z = Real.sqrt (2 / π) * cexp (z ^ 2 / 4) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2) *
        cos (z * t + (a / 2 + 1 / 4) * π) := by
  have h₁ := integral_laplace ha z (w := -I * z) (by rw [mul_pow, neg_sq, I_sq, neg_one_mul])
  have h₂ := integral_laplace ha z (w := I * z) (by rw [mul_pow, I_sq, neg_one_mul])
  have hconn := parabolicCylinderU_connection_rotations (a := a)
    (fun n hn => absurd (congrArg re hn) (by simp; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
    z 1 (Or.inl rfl)
  have hs : (Real.sqrt (2 / π) : ℂ) * Real.sqrt (2 * π) = 2 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = 2 ^ 2 by field_simp,
      Real.sqrt_sq zero_le_two, ofReal_ofNat]
  simp only [cpow_mul_cexp_mul_cos_eq]
  rw [integral_add ((integrableOn_laplace ha _).const_mul _)
    ((integrableOn_laplace ha _).const_mul _), integral_const_mul, integral_const_mul]
  rw [show (1 : ℂ) * I * z = I * z by ring, show -(1 : ℂ) * I * z = -I * z by ring] at hconn
  rw [show (a / 2 + 1 / 4) * π * I = 1 * I * π * (a / 2 + 1 / 4) by ring,
    show -((a / 2 + 1 / 4) * π) * I = -1 * I * π * (a / 2 + 1 / 4) by ring]
  linear_combination (Real.sqrt (2 / π) : ℂ) / 2 * hconn - parabolicCylinderU a z / 2 * hs -
    Real.sqrt (2 / π) / 2 * cexp (1 * I * π * (a / 2 + 1 / 4)) * h₁ -
    Real.sqrt (2 / π) / 2 * cexp (-1 * I * π * (a / 2 + 1 / 4)) * h₂

end TauCeti
