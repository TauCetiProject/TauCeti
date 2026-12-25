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
-- Proof-only: the integral of `exp (a t)` over `(c, ∞)` for `a < 0`.
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
-- Proof-only: integrability of `exp (-b t)` on `(c, ∞)` for `b > 0`.
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The layer-cake formula for `exp (-c f)`

For a nonnegative function `f` and `c > 0`, the exponential moment `∫ exp (-c f) dμ` is the
integral of the sublevel measures `μ {f < y}` against the exponential density `c exp (-c y)` on
`(0, ∞)`:

`∫⁻ x, exp (-c f x) ∂μ = ∫⁻ y > 0, c exp (-c y) μ {f < y}`
(`TauCeti.lintegral_exp_neg_mul_eq_lintegral_measure_lt`).

Pointwise, this is `exp (-c f x) = ∫_{f x}^∞ c exp (-c y) dy`
(`TauCeti.lintegral_ofReal_mul_exp_neg_mul_Ioi`). It turns bounds on the probabilities
`μ {f < y}` that `f` is small into bounds on the exponential moments of `-f`. No finiteness or
σ-finiteness of `μ` is needed: the formula is the layer-cake formula for `exp (-c f)` after the
substitution `t = exp (-c y)` of the levels.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- The levels `exp (-c y)` for `y > 0` fill the interval `(0, 1)` when `c > 0`. -/
private theorem image_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (fun y ↦ Real.exp (-(c * y))) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith)⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨-Real.log t / c, div_pos (neg_pos.2 (Real.log_neg ht0 ht1)) hc, ?_⟩
    rw [mul_div_cancel₀ _ hc.ne', neg_neg, Real.exp_log ht0]

/-- The exponential density `c exp (-c y)`, `c > 0`, gives the half-line `(a, ∞)` the mass
`exp (-c a)`. -/
theorem lintegral_ofReal_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫⁻ y in Ioi a, ENNReal.ofReal (c * Real.exp (-(c * y))) =
      ENNReal.ofReal (Real.exp (-(c * a))) := by
  have hint : IntegrableOn (fun y ↦ c * Real.exp (-(c * y))) (Ioi a) := by
    have h : IntegrableOn (fun y ↦ c * Real.exp (-c * y)) (Ioi a) :=
      (exp_neg_integrableOn_Ioi a hc).const_mul c
    simpa only [neg_mul] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul]
  simp_rw [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hc)]
  congr 1
  field_simp

/-- **The layer-cake formula for `exp (-c f)`.** For `f ≥ 0` almost everywhere and `c > 0`,

`∫⁻ x, exp (-c f x) ∂μ = ∫⁻ y > 0, c exp (-c y) μ {f < y}`.

The measure `μ` is arbitrary. -/
theorem lintegral_exp_neg_mul_eq_lintegral_measure_lt (μ : Measure α) {f : α → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hfm : AEMeasurable f μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * f x))) ∂μ =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * y))) * μ {x | f x < y} := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ μ {x | t < Real.exp (-(c * f x))} with hφ
  -- The layer-cake formula for `exp (-c f)`, whose values lie in `(0, 1]` almost everywhere.
  have hlc : ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * f x))) ∂μ = ∫⁻ t in Ioi 0, φ t :=
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (by fun_prop)
  -- No level `t ≥ 1` is exceeded on a set of positive measure.
  have hφ1 : ∀ t ∈ Ici (1 : ℝ), φ t = 0 := by
    intro t ht
    refine measure_mono_null (fun x hx ↦ ?_) (show μ {x | f x < 0} = 0 from ?_)
    · simp only [mem_ofPred_eq] at hx ⊢
      by_contra hfx
      have : Real.exp (-(c * f x)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (not_lt.1 hfx)))
      linarith [mem_Ici.1 ht]
    · exact measure_mono_null (fun x (hx : f x < 0) ↦ show ¬(0 : α → ℝ) x ≤ f x from not_le.2 hx)
        (ae_iff.1 hf0)
  have hsplit : ∫⁻ t in Ioi 0, φ t = ∫⁻ t in Ioo 0 1, φ t := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
      lintegral_union measurableSet_Ici ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self),
      setLIntegral_congr_fun measurableSet_Ici hφ1, lintegral_zero, add_zero]
  -- The substitution `t = exp (-c y)`.
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y ↦ Real.exp (-(c * y)))
      (Real.exp (-(c * y)) * -c) (Ioi 0) y := fun y _ ↦
    (((hasDerivAt_id y).const_mul c).neg.exp.congr_deriv (by simp)).hasDerivWithinAt
  have hinj : InjOn (fun y ↦ Real.exp (-(c * y))) (Ioi 0) := fun y _ z _ h ↦
    mul_left_cancel₀ hc.ne' (neg_injective (Real.exp_injective h))
  rw [hlc, hsplit, ← image_exp_neg_mul_Ioi hc,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hset : {x | Real.exp (-(c * y)) < Real.exp (-(c * f x))} = {x | f x < y} := by
    ext x
    simp only [mem_ofPred_eq, Real.exp_lt_exp, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hc]
  simp only [hφ]
  rw [hset, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos (Real.exp_pos _),
    mul_comm (Real.exp (-(c * y))) c]

end TauCeti
