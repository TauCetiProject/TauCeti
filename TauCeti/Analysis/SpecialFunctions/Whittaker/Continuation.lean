/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Continuation

/-!
# Continuation of Whittaker's `W_{κ,μ}` across the sheets of the logarithm

Whittaker's function on the logarithmic plane, `Complex.whittakerWLog κ μ w = W_{κ,μ}(e^w)`, is
entire in `w`, and DLMF's `W_{κ,μ}(z e^{2mπi})` is `whittakerWLog κ μ (log z + 2mπi)`. This file
proves the two continuation formulas DLMF 13.14.12 and 13.14.13, which express it on the
principal sheet: for every integer `m`,

`W_{κ,μ}(z e^{2mπi}) = -(-1)^m (2πi sin(2mπμ) / (sin(2πμ) Γ(½ - μ - κ))) 𝐌_{κ,μ}(z)
  + (-1)^m e^{-2mμπi} W_{κ,μ}(z)`,

`(-1)^m W_{κ,μ}(z e^{2mπi}) = -((e^{2κπi} sin(2mπμ) + sin((2m - 2)πμ)) / sin(2πμ)) W_{κ,μ}(z)
  - (2πi e^{κπi} sin(2mπμ) / (sin(2πμ) Γ(½ + μ - κ) Γ(½ - μ - κ))) W_{-κ,μ}(z e^{πi})`,

where `𝐌_{κ,μ} = Complex.regularizedWhittakerMLog` is the regularized Whittaker function (so the
first formula is DLMF's, whose `M_{κ,μ}(z)/Γ(1 + 2μ)` is `𝐌_{κ,μ}(z)`). Each `1 / Γ` is read as
`0` at the poles of `Γ`.

The ratios `sin(2mπμ) / sin(2πμ)` have removable singularities at the half-integers `μ`, where
DLMF reads them as limits. Writing them as the Chebyshev polynomial values
`U_{m-1}(cos 2πμ) = sin(2mπμ) / sin(2πμ)`, entire in `μ`, the two formulas hold for every
`μ` (`Complex.whittakerWLog_add_int_mul_two_pi_mul_I`,
`Complex.neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I`); the forms with sines are
their specializations where `sin(2πμ) ≠ 0`.

The first formula is Tricomi's continuation DLMF 13.2.12 (`Complex.kummerULog_add_two_pi_mul_I`)
in Whittaker's normalization; it extends to the half-integers `μ` by continuity in `μ`. The
second follows from the first by the connection formula DLMF 13.2.41
(`Complex.regularizedHGFun_exp_eq_kummerULog_add`) in Whittaker's normalization,
`𝐌_{κ,μ}(z) = e^{(κ-μ-½)πi} W_{κ,μ}(z) / Γ(½ + μ + κ) + e^{κπi} W_{-κ,μ}(z e^{πi}) / Γ(½ + μ - κ)`,
the reflection formula for `Γ`, and the Chebyshev identity `T_m = X U_{m-1} - U_{m-2}`.

## Main results

* `Complex.whittakerWLog_add_int_mul_two_pi_mul_I`: DLMF 13.14.12 for all `κ`, `μ`, `w`;
* `Complex.whittakerWLog_add_int_mul_two_pi_mul_I_of_sin_ne_zero`: its form with sines;
* `Complex.neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I`: DLMF 13.14.13 for all `κ`,
  `μ`, `w`;
* `Complex.neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I_of_sin_ne_zero`: its form with
  sines.

## References

* NIST Digital Library of Mathematical Functions, 13.14.12 and 13.14.13,
  <https://dlmf.nist.gov/13.14.E12>, <https://dlmf.nist.gov/13.14.E13>.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real

namespace Complex

/-- DLMF 13.2.12 for Tricomi's function with the parameters `a = ½ + μ - κ`, `b = 1 + 2μ` of
`W_{κ,μ}`, where `sin(2πμ) ≠ 0`:
`U(a, b, e^{w+2mπi}) = -2πi e^{-2mμπi} (sin(2mπμ) / sin(2πμ)) Γ(½ - μ - κ)⁻¹ 𝐌(a, b, e^w)
  + e^{-4mμπi} U(a, b, e^w)`. -/
private theorem kummerULog_add_int_mul_two_pi_mul_I_of_sin_ne_zero (κ : ℂ) {μ : ℂ}
    (hμ : sin (2 * π * μ) ≠ 0) (w : ℂ) (m : ℤ) :
    kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) (w + m * (2 * π * I)) =
      -(2 * π * I * cexp (-(2 * m * μ * π * I)) * (sin (2 * m * π * μ) / sin (2 * π * μ)) *
          (Gamma (1 / 2 - μ - κ))⁻¹) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} (cexp w) +
        cexp (-(2 * m * μ * π * I)) * cexp (-(2 * m * μ * π * I)) *
          kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) w := by
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n hn => hμ (by
    -- `2πμ = (n - 1)π`
    rw [show 2 * π * μ = ((n - 1 : ℤ) : ℂ) * π by push_cast; linear_combination π * hn]
    exact sin_int_mul_pi _)
  have hP : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_zpow]; norm_num
  have hpm : cexp (m * (π * I)) = (-1) ^ m := by rw [exp_intCast_mul, exp_pi_mul_I]
  -- `e^{-πi(1+2μ)m} = (-1)^m e^{-2mμπi}`, since `e^{-mπi} = e^{mπi} e^{-2mπi}`
  have h₁ : cexp (-(π * I * (1 + 2 * μ) * m)) = (-1) ^ m * cexp (-(2 * m * μ * π * I)) := by
    rw [← hpm, ← Complex.exp_add, show -(π * I * (1 + 2 * μ) * m) =
      m * (π * I) + -(2 * m * μ * π * I) + (-m : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add _ ((-m : ℤ) * (2 * π * I)), exp_int_mul_two_pi_mul_I, mul_one]
  have h₂ : cexp (-(2 * π * I * (1 + 2 * μ) * m)) =
      cexp (-(2 * m * μ * π * I)) * cexp (-(2 * m * μ * π * I)) := by
    rw [← Complex.exp_add, show -(2 * π * I * (1 + 2 * μ) * m) =
      -(2 * m * μ * π * I) + -(2 * m * μ * π * I) + (-m : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add _ ((-m : ℤ) * (2 * π * I)), exp_int_mul_two_pi_mul_I, mul_one]
  -- `sin(π(1+2μ)m) = (-1)^m sin(2mπμ)`, through `2 sin x = (e^{-ix} - e^{ix}) i`
  have h₃ : sin (π * (1 + 2 * μ) * m) = (-1) ^ m * sin (2 * m * π * μ) := by
    have h := two_sin (π * (1 + 2 * μ) * m)
    have h' := two_sin (2 * m * π * μ)
    rw [show -(π * (1 + 2 * μ) * m) * I = -(π * I * (1 + 2 * μ) * m) by ring, h₁,
      show π * (1 + 2 * μ) * m * I = m * (π * I) + 2 * m * μ * π * I by ring,
      Complex.exp_add, hpm] at h
    rw [show -(2 * m * π * μ) * I = -(2 * m * μ * π * I) by ring,
      show 2 * m * π * μ * I = 2 * m * μ * π * I by ring] at h'
    linear_combination (1 / 2 : ℂ) * h - (1 / 2 : ℂ) * (-1) ^ m * h'
  have h₄ : sin (π * (1 + 2 * μ)) = -sin (2 * π * μ) := by
    rw [show π * (1 + 2 * μ) = 2 * π * μ + π by ring, sin_add_pi]
  rw [show w + m * (2 * π * I) = w + 2 * π * I * m by ring,
    kummerULog_add_two_pi_mul_I _ hb, h₁, h₂, h₃, h₄,
    show 1 + (1 / 2 + μ - κ) - (1 + 2 * μ) = 1 / 2 - μ - κ by ring]
  -- the two sides differ by a multiple of `(-1)^m (-1)^m = 1`
  linear_combination (-(2 * π * I) * cexp (-(2 * m * μ * π * I)) * sin (2 * m * π * μ) *
    (sin (2 * π * μ))⁻¹ * (Gamma (1 / 2 - μ - κ))⁻¹ *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} (cexp w)) * hP

/-- **DLMF 13.14.12** with sines, on the logarithmic plane: where `sin(2πμ) ≠ 0`, for all `κ`,
`w` and every integer `m`,
`W_{κ,μ}(e^{w+2mπi}) = -(-1)^m (2πi sin(2mπμ) / sin(2πμ)) Γ(½ - μ - κ)⁻¹ 𝐌_{κ,μ}(e^w)
  + (-1)^m e^{-2mμπi} W_{κ,μ}(e^w)`. -/
theorem whittakerWLog_add_int_mul_two_pi_mul_I_of_sin_ne_zero (κ : ℂ) {μ : ℂ}
    (hμ : sin (2 * π * μ) ≠ 0) (w : ℂ) (m : ℤ) :
    whittakerWLog κ μ (w + m * (2 * π * I)) =
      -((-1) ^ m * (2 * π * I) * (sin (2 * m * π * μ) / sin (2 * π * μ)) *
          (Gamma (1 / 2 - μ - κ))⁻¹) * regularizedWhittakerMLog κ μ w +
        (-1) ^ m * cexp (-(2 * m * μ * π * I)) * whittakerWLog κ μ w := by
  have hQ : cexp (2 * m * μ * π * I) * cexp (-(2 * m * μ * π * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he : cexp (w + m * (2 * π * I)) = cexp w := by
    rw [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  -- the power `e^{(½+μ)w}` gains the factor `e^{(½+μ)2mπi} = (-1)^m e^{2mμπi}`
  have hc : cexp ((1 / 2 + μ) * (w + m * (2 * π * I))) =
      cexp ((1 / 2 + μ) * w) * ((-1) ^ m * cexp (2 * m * μ * π * I)) := by
    rw [← exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [whittakerWLog_def, whittakerWLog_def, regularizedWhittakerMLog_def, he, hc,
    kummerULog_add_int_mul_two_pi_mul_I_of_sin_ne_zero κ hμ]
  -- the two sides differ by a multiple of `e^{2mμπi} e^{-2mμπi} = 1`
  linear_combination (cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) * (-1) ^ m *
    (-(2 * π * I * (sin (2 * m * π * μ) / sin (2 * π * μ)) * (Gamma (1 / 2 - μ - κ))⁻¹) *
        regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} (cexp w) +
      cexp (-(2 * m * μ * π * I)) * kummerULog (1 / 2 + μ - κ) (1 + 2 * μ) w)) * hQ

/-- **DLMF 13.14.12** on the logarithmic plane, for all `κ`, `μ`, `w` and every integer `m`:
`W_{κ,μ}(e^{w+2mπi}) = -(-1)^m 2πi U_{m-1}(cos 2πμ) Γ(½ - μ - κ)⁻¹ 𝐌_{κ,μ}(e^w)
  + (-1)^m e^{-2mμπi} W_{κ,μ}(e^w)`, where the Chebyshev value
`U_{m-1}(cos 2πμ) = sin(2mπμ) / sin(2πμ)` is DLMF's ratio of sines, continued to the half-integers
`μ`. -/
theorem whittakerWLog_add_int_mul_two_pi_mul_I (κ μ w : ℂ) (m : ℤ) :
    whittakerWLog κ μ (w + m * (2 * π * I)) =
      -((-1) ^ m * (2 * π * I) * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) *
          (Gamma (1 / 2 - μ - κ))⁻¹) * regularizedWhittakerMLog κ μ w +
        (-1) ^ m * cexp (-(2 * m * μ * π * I)) * whittakerWLog κ μ w := by
  -- `μ = b / 2`, and the two sides are continuous in `b` and agree off the integers
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, μ = b / 2 := ⟨2 * μ, by ring⟩
  have hl : Continuous fun c : ℂ => whittakerWLog κ (c / 2) (w + m * (2 * π * I)) :=
    differentiable_whittakerWLog.continuous.comp
      (by fun_prop : Continuous fun c : ℂ => (κ, c / 2, w + m * (2 * π * I)))
  have hW : Continuous fun c : ℂ => whittakerWLog κ (c / 2) w :=
    differentiable_whittakerWLog.continuous.comp
      (by fun_prop : Continuous fun c : ℂ => (κ, c / 2, w))
  have hM : Continuous fun c : ℂ => regularizedWhittakerMLog κ (c / 2) w :=
    differentiable_regularizedWhittakerMLog.continuous.comp
      (by fun_prop : Continuous fun c : ℂ => (κ, c / 2, w))
  have hΓ : Continuous fun c : ℂ => (Gamma (1 / 2 - c / 2 - κ))⁻¹ :=
    differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  have hr : Continuous fun c : ℂ => -((-1) ^ m * (2 * π * I) *
      (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * (c / 2))) * (Gamma (1 / 2 - c / 2 - κ))⁻¹) *
        regularizedWhittakerMLog κ (c / 2) w +
      (-1) ^ m * cexp (-(2 * m * (c / 2) * π * I)) * whittakerWLog κ (c / 2) w := by
    fun_prop
  refine congrFun (hl.ext_on dense_integerComplement hr fun c hc => ?_) b
  have hs : sin (2 * π * (c / 2)) ≠ 0 := by
    rw [show 2 * π * (c / 2) = π * c by ring]
    exact sin_pi_mul_ne_zero hc
  -- off the integers, `U_{m-1}(cos 2πμ) = sin(2mπμ) / sin(2πμ)`
  have hS := Chebyshev.U_complex_cos (2 * π * (c / 2)) (m - 1)
  rw [show (((m - 1 : ℤ) : ℂ) + 1) * (2 * π * (c / 2)) = 2 * m * π * (c / 2) by push_cast; ring]
    at hS
  simp only
  rw [whittakerWLog_add_int_mul_two_pi_mul_I_of_sin_ne_zero κ hs w m, ← hS,
    mul_div_assoc, div_self hs, mul_one]

/-- The connection formula DLMF 13.2.41, upper sign, in Whittaker's normalization:
`𝐌_{κ,μ}(e^w) = e^{-(½+μ-κ)πi} Γ(½ + μ + κ)⁻¹ W_{κ,μ}(e^w)
  + e^{κπi} Γ(½ + μ - κ)⁻¹ W_{-κ,μ}(e^{w+πi})`. -/
private theorem regularizedWhittakerMLog_eq_whittakerWLog_add (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ w =
      cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
        cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerWLog (-κ) μ (w + π * I) := by
  have h := (regularizedHGFun_exp_eq_kummerULog_add (1 / 2 + μ - κ) (1 + 2 * μ) w).1
  rw [show 1 + 2 * μ - (1 / 2 + μ - κ) = 1 / 2 + μ - -κ by ring] at h
  have he : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hx : cexp (-cexp w / 2) * cexp (cexp w) = cexp (-(-cexp w) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hy : cexp ((1 / 2 + μ + κ) * π * I) =
      cexp (κ * π * I) * cexp ((1 / 2 + μ) * (π * I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hz : cexp ((1 / 2 + μ) * (w + π * I)) =
      cexp ((1 / 2 + μ) * w) * cexp ((1 / 2 + μ) * (π * I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [regularizedWhittakerMLog_def, whittakerWLog_def, whittakerWLog_def, h, he, hz,
    show 1 / 2 + μ - -κ = 1 / 2 + μ + κ by ring]
  linear_combination
    ((Gamma (1 / 2 + μ - κ))⁻¹ * kummerULog (1 / 2 + μ + κ) (1 + 2 * μ) (w + π * I) *
      cexp ((1 / 2 + μ) * w)) * (cexp ((1 / 2 + μ + κ) * π * I) * hx + cexp (-(-cexp w) / 2) * hy)

/-- The coefficient of `W_{κ,μ}` in DLMF 13.14.13: with `c = cos 2πμ`,
`2πi U_{m-1}(c) e^{-(½+μ-κ)πi} Γ(½ - μ - κ)⁻¹ Γ(½ + μ + κ)⁻¹
  = e^{2κπi} U_{m-1}(c) + U_{m-2}(c) + e^{-2mμπi}`. -/
private theorem two_pi_mul_I_mul_eval_U_mul_cexp_mul_inv_Gamma (κ μ : ℂ) (m : ℤ) :
    2 * π * I * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) *
        cexp (-((1 / 2 + μ - κ) * π * I)) *
          ((Gamma (1 / 2 - μ - κ))⁻¹ * (Gamma (1 / 2 + μ + κ))⁻¹) =
      cexp (2 * κ * π * I) * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) +
        (Chebyshev.U ℂ (m - 2)).eval (cos (2 * π * μ)) + cexp (-(2 * m * μ * π * I)) := by
  set c := cos (2 * π * μ)
  set S₁ := (Chebyshev.U ℂ (m - 1)).eval c
  set S₂ := (Chebyshev.U ℂ (m - 2)).eval c
  -- `Γ(½ - μ - κ)⁻¹ Γ(½ + μ + κ)⁻¹ = sin(π(½ + μ + κ)) / π` by the reflection formula
  have hrefl : 2 * π * I * ((Gamma (1 / 2 - μ - κ))⁻¹ * (Gamma (1 / 2 + μ + κ))⁻¹) =
      2 * I * sin (π * (1 / 2 + μ + κ)) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← mul_inv, mul_comm (Gamma _), show 1 / 2 - μ - κ = 1 - (1 / 2 + μ + κ) by ring,
      Gamma_mul_Gamma_one_sub, inv_div]
    field_simp
  have hsin := two_sin (π * (1 / 2 + μ + κ))
  have he₁ : cexp (-((1 / 2 + μ - κ) * π * I)) * cexp (-(π * (1 / 2 + μ + κ)) * I) =
      -(c - sin (2 * π * μ) * I) := by
    -- the exponent is `-(2πμ)i - πi`, and `e^{-πi} = e^{πi} e^{-2πi} = -1`
    rw [← Complex.exp_add, show -((1 / 2 + μ - κ) * π * I) + -(π * (1 / 2 + μ + κ)) * I =
      -(2 * π * μ) * I + π * I + ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, Complex.exp_add, exp_pi_mul_I, exp_mul_I,
      cos_neg, sin_neg]
    ring
  have he₂ : cexp (-((1 / 2 + μ - κ) * π * I)) * cexp (π * (1 / 2 + μ + κ) * I) =
      cexp (2 * κ * π * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hQ : cexp (-(2 * m * μ * π * I)) =
      cos (2 * π * μ * m) - sin (2 * π * μ * m) * I := by
    rw [show -(2 * m * μ * π * I) = -(2 * π * μ * m) * I by ring, exp_mul_I, cos_neg, sin_neg]
    ring
  -- `cos(2mπμ) = T_m(c) = c U_{m-1}(c) - U_{m-2}(c)` and `U_{m-1}(c) sin 2πμ = sin(2mπμ)`
  have hT : cos (2 * π * μ * m) = c * S₁ - S₂ := by
    have h := Chebyshev.T_complex_cos (2 * π * μ) m
    rw [Chebyshev.T_eq_U_sub_X_mul_U, Chebyshev.U_eq,
      show (m : ℂ) * (2 * π * μ) = 2 * π * μ * m by ring] at h
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at h
    linear_combination -h
  have hS : S₁ * sin (2 * π * μ) = sin (2 * π * μ * m) := by
    rw [Chebyshev.U_complex_cos]
    congr 1
    push_cast
    ring
  linear_combination (S₁ * cexp (-((1 / 2 + μ - κ) * π * I))) * hrefl +
    (I * S₁ * cexp (-((1 / 2 + μ - κ) * π * I))) * hsin - S₁ * he₁ + S₁ * he₂ - hQ - hT -
    I * hS + (S₁ * cexp (-((1 / 2 + μ - κ) * π * I)) *
      (cexp (-(π * (1 / 2 + μ + κ)) * I) - cexp (π * (1 / 2 + μ + κ) * I))) * I_sq

/-- **DLMF 13.14.13** on the logarithmic plane, for all `κ`, `μ`, `w` and every integer `m`:
`(-1)^m W_{κ,μ}(e^{w+2mπi}) = -(e^{2κπi} U_{m-1}(cos 2πμ) + U_{m-2}(cos 2πμ)) W_{κ,μ}(e^w)
  - 2πi e^{κπi} U_{m-1}(cos 2πμ) Γ(½ + μ - κ)⁻¹ Γ(½ - μ - κ)⁻¹ W_{-κ,μ}(e^{w+πi})`, where the
Chebyshev values `U_{m-1}(cos 2πμ) = sin(2mπμ) / sin(2πμ)` and
`U_{m-2}(cos 2πμ) = sin((2m - 2)πμ) / sin(2πμ)` are DLMF's ratios of sines, continued to the
half-integers `μ`. -/
theorem neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I (κ μ w : ℂ) (m : ℤ) :
    (-1) ^ m * whittakerWLog κ μ (w + m * (2 * π * I)) =
      -(cexp (2 * κ * π * I) * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) +
          (Chebyshev.U ℂ (m - 2)).eval (cos (2 * π * μ))) * whittakerWLog κ μ w -
        2 * π * I * cexp (κ * π * I) * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) *
          (Gamma (1 / 2 + μ - κ))⁻¹ * (Gamma (1 / 2 - μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (w + π * I) := by
  have hP : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_zpow]; norm_num
  -- substitute 13.14.12 and then the connection formula for `𝐌_{κ,μ}`; the coefficient of
  -- `W_{κ,μ}` is `two_pi_mul_I_mul_eval_U_mul_cexp_mul_inv_Gamma`, and `(-1)^m (-1)^m = 1`
  rw [whittakerWLog_add_int_mul_two_pi_mul_I, regularizedWhittakerMLog_eq_whittakerWLog_add]
  linear_combination
    (-((2 * π * I) * (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) *
          (Gamma (1 / 2 - μ - κ))⁻¹) *
        (cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerWLog (-κ) μ (w + π * I)) +
      cexp (-(2 * m * μ * π * I)) * whittakerWLog κ μ w) * hP -
    whittakerWLog κ μ w * two_pi_mul_I_mul_eval_U_mul_cexp_mul_inv_Gamma κ μ m

/-- **DLMF 13.14.13** with sines, on the logarithmic plane: where `sin(2πμ) ≠ 0`, for all `κ`,
`w` and every integer `m`,
`(-1)^m W_{κ,μ}(e^{w+2mπi}) =
  -((e^{2κπi} sin(2mπμ) + sin((2m - 2)πμ)) / sin(2πμ)) W_{κ,μ}(e^w)
  - 2πi e^{κπi} (sin(2mπμ) / sin(2πμ)) Γ(½ + μ - κ)⁻¹ Γ(½ - μ - κ)⁻¹ W_{-κ,μ}(e^{w+πi})`. -/
theorem neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I_of_sin_ne_zero (κ : ℂ) {μ : ℂ}
    (hμ : sin (2 * π * μ) ≠ 0) (w : ℂ) (m : ℤ) :
    (-1) ^ m * whittakerWLog κ μ (w + m * (2 * π * I)) =
      -((cexp (2 * κ * π * I) * sin (2 * m * π * μ) + sin ((2 * m - 2) * π * μ)) /
          sin (2 * π * μ)) * whittakerWLog κ μ w -
        2 * π * I * cexp (κ * π * I) * (sin (2 * m * π * μ) / sin (2 * π * μ)) *
          (Gamma (1 / 2 + μ - κ))⁻¹ * (Gamma (1 / 2 - μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (w + π * I) := by
  have h₁ : (Chebyshev.U ℂ (m - 1)).eval (cos (2 * π * μ)) =
      sin (2 * m * π * μ) / sin (2 * π * μ) :=
    eq_div_of_mul_eq hμ (by rw [Chebyshev.U_complex_cos]; congr 1; push_cast; ring)
  have h₂ : (Chebyshev.U ℂ (m - 2)).eval (cos (2 * π * μ)) =
      sin ((2 * m - 2) * π * μ) / sin (2 * π * μ) :=
    eq_div_of_mul_eq hμ (by rw [Chebyshev.U_complex_cos]; congr 1; push_cast; ring)
  rw [neg_one_zpow_mul_whittakerWLog_add_int_mul_two_pi_mul_I, h₁, h₂]
  ring

end Complex
