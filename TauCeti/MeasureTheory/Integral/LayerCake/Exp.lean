/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Exp
-- Proof-only: the derivative of `exp (-(c y))`.
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
-- Proof-only: the one-dimensional change of variables for Lebesgue integrals.
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The layer-cake formula for `exp (-c f)`

For a real function `f` and `c > 0`, the exponential moment `∫ exp (-c f) dμ` is the integral of
the sublevel measures `μ {f < y}` against the weight `c exp (-c y)`:

`∫⁻ x, exp (-c f x) ∂μ = ∫⁻ y, c exp (-c y) μ {f < y}`
(`MeasureTheory.Measure.lintegral_exp_neg_mul_eq_lintegral_measure_lt`).

If `f ≥ 0` almost everywhere, only the levels `y > 0` contribute, and the weight on them is the
exponential density (`MeasureTheory.Measure.lintegral_exp_neg_mul_eq_setLIntegral_measure_lt`).

The formula turns bounds on the probabilities `μ {f < y}` that `f` is small into bounds on the
exponential moments of `-f`. No finiteness or σ-finiteness of `μ` is needed: it is the layer-cake
formula for `exp (-c f)` after the substitution `t = exp (-c y)` of the levels.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- **The layer-cake formula for `exp (-c f)`.** For a real function `f` and `c > 0`,

`∫⁻ x, exp (-c f x) ∂μ = ∫⁻ y, c exp (-c y) μ {f < y}`.

The measure `μ` is arbitrary. -/
theorem lintegral_exp_neg_mul_eq_lintegral_measure_lt (μ : Measure α) {f : α → ℝ}
    (hfm : AEMeasurable f μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * f x))) ∂μ =
      ∫⁻ y, ENNReal.ofReal (c * Real.exp (-(c * y))) * μ {x | f x < y} := by
  -- The substitution `t = exp (-c y)` of the levels, which maps `ℝ` onto `(0, ∞)`.
  have hderiv : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun y ↦ Real.exp (-(c * y)))
      (Real.exp (-(c * y)) * -c) univ y := fun y _ ↦
    (((hasDerivAt_id y).const_mul c).neg.exp.congr_deriv (by simp)).hasDerivWithinAt
  have hinj : InjOn (fun y ↦ Real.exp (-(c * y))) univ := fun y _ z _ h ↦
    mul_left_cancel₀ hc.ne' (neg_injective (Real.exp_injective h))
  have himage : (fun y ↦ Real.exp (-(c * y))) '' univ = Ioi 0 := by
    rw [image_univ, ← Real.range_exp]
    exact (neg_surjective.comp (mul_left_surjective₀ hc.ne')).range_comp Real.exp
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop),
    ← himage, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj,
    setLIntegral_univ]
  refine lintegral_congr fun y ↦ ?_
  simp only [Real.exp_lt_exp, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hc]
  rw [abs_mul, abs_neg, abs_of_pos hc, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _) c]

/-- **The layer-cake formula for `exp (-c f)`, nonnegative case.** For `f ≥ 0` almost everywhere
and `c > 0`,

`∫⁻ x, exp (-c f x) ∂μ = ∫⁻ y > 0, c exp (-c y) μ {f < y}`.

The measure `μ` is arbitrary. -/
theorem lintegral_exp_neg_mul_eq_setLIntegral_measure_lt (μ : Measure α) {f : α → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hfm : AEMeasurable f μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * f x))) ∂μ =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) * μ {x | f x < y} := by
  rw [μ.lintegral_exp_neg_mul_eq_lintegral_measure_lt hfm hc]
  -- The levels `y ≤ 0` do not contribute.
  refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
  by_contra hy0
  have hnull : μ {x | f x < y} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hf0] with x hx
    rw [Pi.zero_apply] at hx
    rw [not_lt]
    exact (notMem_Ioi.1 hy0).trans hx
  simp [hnull] at hy

end MeasureTheory.Measure
