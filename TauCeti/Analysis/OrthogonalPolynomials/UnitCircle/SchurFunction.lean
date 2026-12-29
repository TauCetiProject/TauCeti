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

* `MeasureTheory.Measure.measureSchur μ`: the Schur function of `μ`.

## Main results

* `MeasureTheory.Measure.isSchurFunction_measureSchur`: for a probability measure,
  `measureSchur μ` is a Schur function.
* `MeasureTheory.Measure.herglotzTransform_eq_one_add_div_one_sub`: on the unit disc the
  Herglotz transform of a probability measure is `(1 + z f(z)) / (1 - z f(z))` with
  `f = measureSchur μ`.
* `TauCeti.IsSchurFunction.exists_isProbabilityMeasure_eqOn_measureSchur`: every Schur function is,
  on the unit disc, the Schur function of a probability measure.
* `MeasureTheory.Measure.measureSchur_zero`: the value at `0` is the moment `∫ ζ⁻¹ dμ(ζ)`.
* `Circle.eqOn_measureSchur_dirac`: the Schur function of the unit mass at `ζ` is the constant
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

open TauCeti

namespace MeasureTheory.Measure

/-- The **Schur function** of a measure `μ` on the unit circle: with `F` the Herglotz transform of
`μ`, it is `(F(z) - 1) / (z (F(z) + 1))` for `z ≠ 0` and `F'(0) / 2` at `0`. For a probability
measure this is the value at `0` that makes it continuous there. -/
def measureSchur (μ : Measure Circle) (z : ℂ) : ℂ :=
  if z = 0 then deriv μ.herglotzTransform 0 / 2
  else (μ.herglotzTransform z - 1) / (z * (μ.herglotzTransform z + 1))

/-- The Schur function of a measure away from `0`. -/
theorem measureSchur_of_ne_zero (μ : Measure Circle) {z : ℂ} (hz : z ≠ 0) :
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

/-- The function `(F - 1) / (F + 1)`, with `F` the Herglotz transform of a finite measure, is a
Schur function. -/
theorem isSchurFunction_herglotzTransform_sub_one_div_add_one (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    IsSchurFunction fun z ↦ (μ.herglotzTransform z - 1) / (μ.herglotzTransform z + 1) where
  differentiableOn := (μ.differentiableOn_herglotzTransform.sub_const 1).div
    (μ.differentiableOn_herglotzTransform.add_const 1)
    fun _ hz ↦ μ.herglotzTransform_add_one_ne_zero hz
  mapsTo z hz := by
    -- Multiplication by `I` maps the right half-plane to the upper half-plane.
    have hne : I * μ.herglotzTransform z + I ≠ 0 := by
      rw [← mul_add_one]
      exact mul_ne_zero I_ne_zero (μ.herglotzTransform_add_one_ne_zero hz)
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
  · rw [measureSchur_of_ne_zero μ hz, dslope_of_ne _ hz, slope_def_field, h0]
    simp [div_div, mul_comm z]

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
  have hF := μ.herglotzTransform_add_one_ne_zero hz
  rw [measureSchur_of_ne_zero μ hz0]
  have hden : 1 - z * ((μ.herglotzTransform z - 1) / (z * (μ.herglotzTransform z + 1))) =
      2 / (μ.herglotzTransform z + 1) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

/-- Every Schur function is, on the unit disc, the Schur function of a probability measure on the
unit circle: the measure that represents `(1 + z f(z)) / (1 - z f(z))` in Herglotz's theorem. -/
theorem _root_.TauCeti.IsSchurFunction.exists_isProbabilityMeasure_eqOn_measureSchur {f : ℂ → ℂ}
    (hf : IsSchurFunction f) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ EqOn (measureSchur μ) f (ball 0 1) := by
  have hlt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖z * f z‖ < 1 := by
    rw [norm_mul]
    nlinarith [mem_ball_zero_iff.1 hz, hf.norm_apply_le_one hz, norm_nonneg z, norm_nonneg (f z)]
  have hne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z * f z ≠ 0 := fun h ↦ by
    simpa [← sub_eq_zero.1 h] using hlt hz
  have hd : DifferentiableOn ℂ (fun z ↦ (1 + z * f z) / (1 - z * f z)) (ball 0 1) :=
    ((differentiableOn_id.mul hf.differentiableOn).const_add 1).div
      ((differentiableOn_id.mul hf.differentiableOn).const_sub 1) fun z hz ↦ hne hz
  have hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ ((1 + z * f z) / (1 - z * f z)).re := fun z hz ↦ by
    have h := normSq_eq_norm_sq (z * f z)
    rw [div_re, ← add_div]
    refine div_nonneg ?_ (normSq_nonneg _)
    rw [normSq_apply] at h
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
    nlinarith [hlt hz, norm_nonneg (z * f z)]
  obtain ⟨μ, _, hμ⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hd hre
  simp only [zero_mul, add_zero, sub_zero, div_one, one_im, ofReal_zero] at hμ
  have hprob : IsProbabilityMeasure μ := by
    have h := hμ 0 (mem_ball_self one_pos)
    rw [herglotzTransform_zero] at h
    exact isProbabilityMeasure_iff_real.2 (by simpa using congrArg re h.symm)
  have hoff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : measureSchur μ z = f z := by
    have h := hne hz
    have h2 : μ.herglotzTransform z + 1 = 2 / (1 - z * f z) := by
      rw [← hμ z hz]
      field_simp
      ring
    rw [measureSchur_of_ne_zero μ hz0, h2, ← hμ z hz]
    field_simp
    ring
  refine ⟨μ, hprob, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · -- Both functions are continuous at `0` and agree off `0`.
    have hμf := ((isSchurFunction_measureSchur μ).analyticAt hz).continuousAt
    refine ((hμf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hf.analyticAt hz).continuousAt).1 ?_).eq_of_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with w hw0 hw using hoff hw hw0
  · exact hoff hz hz0

end MeasureTheory.Measure

namespace Circle

open MeasureTheory.Measure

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
  have hdz := (Measure.dirac ζ).herglotzTransform_add_one_ne_zero hz
  rw [hF] at hdz
  rw [measureSchur_of_ne_zero _ hz0, hF]
  field_simp
  ring

end Circle
