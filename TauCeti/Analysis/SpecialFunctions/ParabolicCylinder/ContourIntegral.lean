/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.Gaussian.LinePower
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi

/-!
# Straight-line contour integrals for the parabolic cylinder functions

Weber's functions `U(a, z)` and `V(a, z)` are integrals over straight lines, for every complex `a`
and `z` and with principal powers. For `c > 0`,

`U(a, z) = e^{z²/4}/√(2π) ∫_ℝ e^{−z w + w²/2} w^{−a−½} dy`, `w = c + i y` (DLMF 12.5.6),

and `V(a, z)` is `e^{−z²/4}/(2π)` times the sum of the integrals of `e^{z w − w²/2} w^{a−½}` over
the lines `w = s ± i c`, both from left to right (DLMF 12.5.7). Unlike the Laplace form DLMF 12.5.1,
these need no restriction on `a`: the lines avoid the branch point `w = 0`.

For `Re a > −½` the formula for `U` is the Laplace form, by Euler's integral for the power and
Fubini's theorem. Both sides satisfy the recurrence DLMF 12.8.1 in `a`, which gives all other `a`.
The quarter turns `w ↦ ± i w` carry the two horizontal lines to the vertical one, so each integral
in the formula for `V` is a multiple of `U(−a, ∓ i z)`, and the connection formula DLMF 12.2.20
combines them.

The integrals converge absolutely by
`TauCeti.integrable_cexp_neg_mul_add_sq_div_two_mul_cpow` and
`TauCeti.integrable_cexp_mul_sub_sq_div_two_mul_cpow`.

## Main results

* `TauCeti.parabolicCylinderU_eq_integral_vertical`: DLMF 12.5.6.
* `TauCeti.integral_cexp_mul_sub_sq_div_two_mul_cpow`: the integral over a single line
  `w = s ± i c` in terms of `U(−a, ∓ i z)`.
* `TauCeti.parabolicCylinderV_eq_integral_horizontal`: DLMF 12.5.7.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(ii)](https://dlmf.nist.gov/12.5.ii),
  equations 12.5.6 and 12.5.7.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Exercise 7.9, p. 190 (the integral for `U`).
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- DLMF 12.5.6 for `Re a > −½`, from the Laplace form DLMF 12.5.1. -/
private theorem parabolicCylinderU_eq_integral_vertical_of_re {c : ℝ} (hc : 0 < c) {a : ℂ}
    (ha : -1 / 2 < a.re) (z : ℂ) :
    parabolicCylinderU a z = cexp (z ^ 2 / 4) / Real.sqrt (2 * π) *
      ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (-a - 1 / 2) := by
  have hs : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hπ : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have h := Gamma_mul_integral_cexp_neg_mul_add_sq_div_two_mul_cpow_neg hc hs z
  have hint : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (1 / 2 + a - 1) * cexp (-(z + t) ^ 2 / 2) =
      cexp (-z ^ 2 / 2) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  rw [hint, show -(1 / 2 + a) = -a - 1 / 2 by ring] at h
  have hexp : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 2) = cexp (-z ^ 2 / 4) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [parabolicCylinderU_eq_integral ha, ← hexp, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff hΓ hπ]
  linear_combination -cexp (z ^ 2 / 4) * h

/-- **The contour integral for `U`** (DLMF 12.5.6): for every `c > 0` and all complex `a` and `z`,
`U(a, z) = e^{z²/4}/√(2π) ∫_ℝ e^{−z w + w²/2} w^{−a−½} dy`, where `w = c + i y`. The integral
converges absolutely (`TauCeti.integrable_cexp_neg_mul_add_sq_div_two_mul_cpow`). -/
theorem parabolicCylinderU_eq_integral_vertical {c : ℝ} (hc : 0 < c) (a z : ℂ) :
    parabolicCylinderU a z = cexp (z ^ 2 / 4) / Real.sqrt (2 * π) *
      ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (-a - 1 / 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  replace hn : -1 / 2 - n < a.re := by linarith
  -- Lower `Re a` by the recurrence, which expresses the parameter `a` by `a + 1` and `a + 2`.
  induction n generalizing a with
  | zero => exact parabolicCylinderU_eq_integral_vertical_of_re hc (by simpa using hn) z
  | succ n ih =>
    push_cast at hn
    have h₁ := ih (a + 1) (by simp; linarith)
    have h₂ := ih (a + 1 + 1) (by simp; linarith)
    have hU := parabolicCylinderU_recurrence (a + 1) z
    have hI := integral_cexp_neg_mul_add_sq_div_two_mul_cpow_add_one hc z (-(a + 1) - 1 / 2)
    rw [show -(a + 1) - 1 / 2 + 1 = -a - 1 / 2 by ring,
      show -(a + 1) - 1 / 2 - 1 = -(a + 1 + 1) - 1 / 2 by ring] at hI
    rw [add_sub_cancel_right] at hU
    rw [hI]
    linear_combination -hU + z * h₁ + (a + 1 + 1 / 2) * h₂

/-- A principal power of `± i w` for `w` in the open right half-plane:
`(± i w) ^ p = e^{± i π p/2} w ^ p`. -/
private theorem sign_mul_I_mul_cpow {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {w : ℂ} (hw : 0 < w.re)
    (p : ℂ) : (ε * I * w) ^ p = cexp (ε * I * π * (p / 2)) * w ^ p := by
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  rcases hε with rfl | rfl
  · rw [one_mul, Complex.mul_cpow (by rw [arg_I]; constructor <;> linarith), I_cpow]
    ring_nf
  · rw [neg_one_mul, Complex.mul_cpow (by rw [arg_neg_I]; constructor <;> linarith), neg_I_cpow]
    ring_nf

/-- **The integral over one horizontal line**: for `c > 0`, a sign `ε = ± 1` and all complex `a`
and `z`, `∫_ℝ e^{z w − w²/2} w^{a−½} ds = √(2π) e^{z²/4} e^{ε i π (a/2 − ¼)} U(−a, −ε i z)`, where
`w = s + ε i c`. -/
theorem integral_cexp_mul_sub_sq_div_two_mul_cpow {c : ℝ} (hc : 0 < c) (a z ε : ℂ)
    (hε : ε = 1 ∨ ε = -1) :
    ∫ s : ℝ, cexp (z * (s + ε * c * I) - (s + ε * c * I) ^ 2 / 2) *
        (s + ε * c * I) ^ (a - 1 / 2) =
      Real.sqrt (2 * π) * cexp (z ^ 2 / 4) * cexp (ε * I * π * (a / 2 - 1 / 4)) *
        parabolicCylinderU (-a) (-ε * I * z) := by
  obtain ⟨δ, rfl, hδ⟩ : ∃ δ : ℝ, ε = δ ∧ (δ = 1 ∨ δ = -1) := by
    rcases hε with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hδ₂ : (δ : ℂ) ^ 2 = 1 := by rcases hδ with rfl | rfl <;> simp
  -- The quarter turn `w = δ i (c + i y)` with `y = −δ s`.
  let K : ℝ → ℂ := fun y => cexp (-(-δ * I * z) * (c + y * I) + (c + y * I) ^ 2 / 2) *
    (c + y * I) ^ (-(-a) - 1 / 2)
  have hK (s : ℝ) :
      cexp (z * (s + δ * c * I) - (s + δ * c * I) ^ 2 / 2) * (s + δ * c * I) ^ (a - 1 / 2) =
      cexp (δ * I * π * (a / 2 - 1 / 4)) * K (-δ * s) := by
    have hw : (s + δ * c * I : ℂ) = δ * I * (c + (-δ * s : ℝ) * I) := by
      push_cast
      linear_combination (-(s : ℂ)) * hδ₂ + (δ : ℂ) ^ 2 * s * I_sq
    have hsq : (δ * I) ^ 2 = (-1 : ℂ) := by rw [mul_pow, hδ₂, I_sq, one_mul]
    simp only [K]
    rw [hw, sign_mul_I_mul_cpow hε (by simpa using hc), neg_neg, mul_left_comm,
      show (a - 1 / 2) / 2 = a / 2 - 1 / 4 by ring]
    congr 3
    linear_combination (-(c + (-δ * s : ℝ) * I : ℂ) ^ 2 / 2) * hsq
  have hsub : ∫ s : ℝ, K (-δ * s) = ∫ y : ℝ, K y := by
    rcases hδ with rfl | rfl
    · simpa using integral_neg_eq_self K volume
    · simp
  have hU : parabolicCylinderU (-a) (-δ * I * z) =
      cexp ((-δ * I * z) ^ 2 / 4) / Real.sqrt (2 * π) * ∫ y : ℝ, K y :=
    parabolicCylinderU_eq_integral_vertical hc (-a) (-δ * I * z)
  have hz : (-δ * I * z) ^ 2 / 4 = -(z ^ 2 / 4) := by
    linear_combination (z ^ 2 * I ^ 2 / 4) * hδ₂ + (z ^ 2 / 4) * I_sq
  have hπ : (Real.sqrt (2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  rw [hz, Complex.exp_neg] at hU
  simp only [hK]
  rw [integral_const_mul, hsub, hU]
  generalize ∫ y : ℝ, K y = J
  field_simp [Complex.exp_ne_zero]

/-- **The contour integral for `V`** (DLMF 12.5.7): for every real `c ≠ 0` and all complex `a` and
`z`, `V(a, z)` is `e^{−z²/4}/(2π)` times the sum of the integrals of `e^{z w − w²/2} w^{a−½}` over
the lines `w = s + i c` and `w = s − i c`, `s : ℝ`. The sign of `c` only exchanges the two lines.
The integrals converge absolutely (`TauCeti.integrable_cexp_mul_sub_sq_div_two_mul_cpow`). -/
theorem parabolicCylinderV_eq_integral_horizontal {c : ℝ} (hc : c ≠ 0) (a z : ℂ) :
    parabolicCylinderV a z = cexp (-z ^ 2 / 4) / (2 * π) *
      ((∫ s : ℝ, cexp (z * (s + c * I) - (s + c * I) ^ 2 / 2) * (s + c * I) ^ (a - 1 / 2)) +
        ∫ s : ℝ, cexp (z * (s - c * I) - (s - c * I) ^ 2 / 2) * (s - c * I) ^ (a - 1 / 2)) := by
  wlog hpos : 0 < c generalizing c
  · have h := this (neg_ne_zero.2 hc) (neg_pos.2 ((not_lt.1 hpos).lt_of_ne hc))
    rw [h, add_comm]
    simp [sub_eq_add_neg]
  have hp := integral_cexp_mul_sub_sq_div_two_mul_cpow hpos a z 1 (Or.inl rfl)
  have hm := integral_cexp_mul_sub_sq_div_two_mul_cpow hpos a z (-1) (Or.inr rfl)
  have hVp := parabolicCylinderV_eq_add_rotation a z 1 (Or.inl rfl)
  have hVm := parabolicCylinderV_eq_add_rotation a z (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, neg_neg, ← sub_eq_add_neg] at hp hm hVp hVm
  have hexp : cexp (-z ^ 2 / 4) * cexp (z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  have hroot : (Real.sqrt (2 * π) : ℂ) / (2 * π) = Real.sqrt (2 / π) / 2 := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [ofReal_sqrt_two_mul_pi]
    field_simp
  rw [hp, hm]
  generalize cexp (I * π * (a / 2 - 1 / 4)) = A at *
  generalize cexp (-(I * π * (a / 2 - 1 / 4))) = B at *
  linear_combination hVp / 2 + hVm / 2 -
    (A * parabolicCylinderU (-a) (-(I * z)) + B * parabolicCylinderU (-a) (I * z)) *
      (cexp (-z ^ 2 / 4) * cexp (z ^ 2 / 4) * hroot + Real.sqrt (2 / π) / 2 * hexp)

end TauCeti
