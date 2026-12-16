/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Pick.Schur
public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The Schur function of a measure on the unit circle

The Herglotz transform `F(z) = ∫ (ζ + z) / (ζ - z) dμ(ζ)` of a probability measure `μ` on the unit
circle, its Carathéodory function, is holomorphic on the unit disc with nonnegative real part and
`F(0) = 1`. The *Schur function* of `μ` is the function `f` with
`F(z) = (1 + z f(z)) / (1 - z f(z))`, that is
`f(z) = (F(z) - 1) / (z (F(z) + 1))` for `z ≠ 0` and `f(0) = F'(0) / 2`. This file proves that it is
a Schur function: it is holomorphic on the unit disc and bounded there by `1`.

The definition makes sense for every measure. The bound needs total mass one: if `F(0) ≠ 1`, then
`f` has a pole at `0`.

## Main definitions

* `TauCeti.measureSchur μ`: the Schur function of `μ`.

## Main results

* `TauCeti.isSchurFunction_measureSchur`: for a probability measure, `measureSchur μ` is a Schur
  function.
* `TauCeti.herglotzTransform_eq_one_add_div_one_sub`: on the unit disc the Herglotz transform of a
  probability measure is `(1 + z f(z)) / (1 - z f(z))` with `f = measureSchur μ`.
* `TauCeti.measureSchur_zero`: the value at `0` is the moment `∫ ζ⁻¹ dμ(ζ)`.
* `TauCeti.eqOn_measureSchur_dirac`: the Schur function of the unit mass at `ζ` is the constant
  `ζ⁻¹` on the unit disc.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), (2.4) and (2.5) in §2 of the
  preprint arXiv:math/0502485v1.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions: From Euler's Point of View*,
  Encyclopedia of Mathematics and its Applications 122, Cambridge University Press, 2008,
  Theorem 8.2, p. 323.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set

namespace TauCeti

/-- The **Schur function** of a measure `μ` on the unit circle: with `F` the Herglotz transform of
`μ`, it is `(F(z) - 1) / (z (F(z) + 1))` for `z ≠ 0` and `F'(0) / 2` at `0`. For a probability
measure this is the value at `0` that makes it continuous there. -/
def measureSchur (μ : Measure Circle) (z : ℂ) : ℂ :=
  if z = 0 then deriv μ.herglotzTransform 0 / 2
  else (μ.herglotzTransform z - 1) / (z * (μ.herglotzTransform z + 1))

/-- The Schur function of a measure away from `0`. -/
theorem measureSchur_of_ne (μ : Measure Circle) {z : ℂ} (hz : z ≠ 0) :
    measureSchur μ z = (μ.herglotzTransform z - 1) / (z * (μ.herglotzTransform z + 1)) :=
  ite_eq_right hz

/-- The Schur function of a measure at `0` is half the derivative of the Herglotz transform. -/
theorem measureSchur_zero_eq_deriv (μ : Measure Circle) :
    measureSchur μ 0 = deriv μ.herglotzTransform 0 / 2 :=
  ite_eq_left rfl

/-- The value at `0` of the Schur function of a finite measure is the moment `∫ ζ⁻¹ dμ(ζ)`. -/
@[simp]
theorem measureSchur_zero (μ : Measure Circle) [IsFiniteMeasure μ] :
    measureSchur μ 0 = μ.circleMoment (-1) := by
  have hd := (μ.hasDerivAt_herglotzTransform (mem_ball_self one_pos)).deriv
  rw [measureSchur_zero_eq_deriv, hd, Measure.circleMoment_def, ← integral_div]
  congr 1 with z
  have : (z : ℂ) ≠ 0 := z.coe_ne_zero
  rw [zpow_neg_one, sub_zero]
  field_simp

/-- On the unit disc the Herglotz transform does not take the value `-1`. -/
private theorem herglotzTransform_add_one_ne_zero (μ : Measure Circle) {z : ℂ}
    (hz : z ∈ ball 0 1) : μ.herglotzTransform z + 1 ≠ 0 := fun h ↦ by
  have h1 := congrArg re h
  rw [add_re, one_re, zero_re] at h1
  linarith [μ.re_herglotzTransform_nonneg hz]

/-- The function `(F - 1) / (F + 1)`, with `F` the Herglotz transform of a finite measure, is a
Schur function. -/
theorem isSchurFunction_herglotzTransform_sub_one_div_add_one (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    IsSchurFunction fun z ↦ (μ.herglotzTransform z - 1) / (μ.herglotzTransform z + 1) where
  differentiableOn := (μ.differentiableOn_herglotzTransform.sub_const 1).div
    (μ.differentiableOn_herglotzTransform.add_const 1)
    fun _ hz ↦ herglotzTransform_add_one_ne_zero μ hz
  mapsTo z hz := by
    -- Multiplication by `I` maps the right half-plane to the upper half-plane.
    have hne : I * μ.herglotzTransform z + I ≠ 0 := by
      rw [← mul_add_one]
      exact mul_ne_zero I_ne_zero (herglotzTransform_add_one_ne_zero μ hz)
    have h := (norm_sub_I_div_add_I_le_one_iff hne).mpr
      (by simpa using μ.re_herglotzTransform_nonneg hz)
    rw [mem_closedBall_zero_iff]
    rwa [← mul_sub_one, ← mul_add_one, mul_div_mul_left _ _ I_ne_zero] at h

/-- The Schur function of a probability measure is the divided difference at `0` of
`(F - 1) / (F + 1)`, with `F` the Herglotz transform. -/
theorem measureSchur_eq_dslope (μ : Measure Circle) [IsProbabilityMeasure μ] :
    measureSchur μ =
      dslope (fun z ↦ (μ.herglotzTransform z - 1) / (μ.herglotzTransform z + 1)) 0 := by
  have h0 : μ.herglotzTransform 0 = 1 := by simp
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · have hF := (μ.differentiableOn_herglotzTransform.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have h2 : μ.herglotzTransform 0 + 1 ≠ 0 := by rw [h0]; norm_num
    rw [dslope_same, ((hF.sub_const 1).fun_div (hF.add_const 1) h2).deriv, h0,
      measureSchur_zero_eq_deriv]
    ring
  · rw [measureSchur_of_ne μ hz, dslope_of_ne _ hz, slope_def_field, h0, sub_self, zero_div,
      sub_zero, sub_zero, div_div, mul_comm z]

/-- **The Schur function of a probability measure is a Schur function** (Khrushchev, Theorem 8.2;
Simon, (2.4) and (2.5)): it is holomorphic on the open unit disc and bounded there by `1`. -/
theorem isSchurFunction_measureSchur (μ : Measure Circle) [IsProbabilityMeasure μ] :
    IsSchurFunction (measureSchur μ) := by
  rw [measureSchur_eq_dslope]
  exact (isSchurFunction_herglotzTransform_sub_one_div_add_one μ).dslope_zero (by simp)

/-- On the unit disc the Herglotz transform `F` of a probability measure is recovered from its
Schur function `f` by `F(z) = (1 + z f(z)) / (1 - z f(z))` (Simon, (2.4)). -/
theorem herglotzTransform_eq_one_add_div_one_sub (μ : Measure Circle) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : z ∈ ball 0 1) :
    μ.herglotzTransform z = (1 + z * measureSchur μ z) / (1 - z * measureSchur μ z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hF := herglotzTransform_add_one_ne_zero μ hz
  have hf : z * measureSchur μ z =
      (μ.herglotzTransform z - 1) / (μ.herglotzTransform z + 1) := by
    rw [measureSchur_of_ne μ hz0, ← mul_div_assoc, mul_div_mul_left _ _ hz0]
  have h1 : 1 - z * measureSchur μ z = 2 / (μ.herglotzTransform z + 1) := by
    rw [hf, one_sub_div hF]
    ring
  have h2 : 1 + z * measureSchur μ z =
      2 * μ.herglotzTransform z / (μ.herglotzTransform z + 1) := by
    rw [hf, one_add_div hF]
    ring
  rw [h1, h2, div_div_div_cancel_right₀ hF, mul_div_cancel_left₀ _ two_ne_zero]

/-- The Schur function of the unit mass at a point `ζ` of the circle is the constant `ζ⁻¹` on the
unit disc. -/
theorem eqOn_measureSchur_dirac (ζ : Circle) :
    EqOn (measureSchur (Measure.dirac ζ)) (fun _ ↦ (ζ : ℂ)⁻¹) (ball 0 1) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [Measure.circleMoment_def]
  have hζ : (ζ : ℂ) ≠ 0 := ζ.coe_ne_zero
  have hne : (ζ : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, mem_ball_zero_iff, Circle.norm_coe] at hz
    exact lt_irrefl _ hz
  have hF : (Measure.dirac ζ).herglotzTransform z = (ζ + z) / (ζ - z) := by
    rw [Measure.herglotzTransform_def, integral_dirac]
  have h1 : ((ζ : ℂ) + z) / (ζ - z) - 1 = z * 2 / (ζ - z) := by
    rw [div_sub_one hne]
    ring
  have h2 : z * (((ζ : ℂ) + z) / (ζ - z) + 1) = z * 2 * ζ / (ζ - z) := by
    rw [div_add_one hne]
    ring
  rw [measureSchur_of_ne _ hz0, hF, h1, h2, div_div_div_cancel_right₀ hne,
    div_mul_cancel_left₀ (mul_ne_zero hz0 two_ne_zero)]

end TauCeti
