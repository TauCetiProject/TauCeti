/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Normalized
import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Unique

/-!
# Outer functions normalized at infinity

Exponentiating the normalized Schwarz integral of a real Lebesgue-integrable function gives
an outer function tending to one as the imaginary part tends to infinity. The normalization
multiplies the usual outer function by a constant of modulus one.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {h : ℝ → ℝ}

/-- The outer function with real log-modulus `h`, normalized at infinity. -/
def upperHalfPlaneOuterNormalized (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  exp (upperHalfPlaneSchwarzIntegralFunNormalized (fun x ↦ (h x : ℂ)) z)

/-- The defining formula for the normalized outer function. -/
theorem upperHalfPlaneOuterNormalized_def (h : ℝ → ℝ) (z : ℂ) :
    upperHalfPlaneOuterNormalized h z =
      exp (upperHalfPlaneSchwarzIntegralFunNormalized (fun x ↦ (h x : ℂ)) z) :=
  (rfl)

/-- The normalized outer function is nonzero at every point. -/
@[simp]
theorem upperHalfPlaneOuterNormalized_ne_zero (h : ℝ → ℝ) (z : ℂ) :
    upperHalfPlaneOuterNormalized h z ≠ 0 := by
  rw [upperHalfPlaneOuterNormalized_def]
  exact exp_ne_zero _

/-- The normalized outer function of zero data is identically one. -/
@[simp]
theorem upperHalfPlaneOuterNormalized_zero : upperHalfPlaneOuterNormalized 0 = 1 := by
  funext z
  simp [upperHalfPlaneOuterNormalized_def, upperHalfPlaneSchwarzIntegralFunNormalized_def]

/-- The normalized and ordinary outer functions differ by a constant phase for
Lebesgue-integrable real data. -/
theorem upperHalfPlaneOuterNormalized_eq_mul_upperHalfPlaneOuter (hh : Integrable h)
    {z : ℂ} (hz : z.im ≠ 0) :
    upperHalfPlaneOuterNormalized h z =
      exp (-(I / π) * Complex.ofReal (∫ x : ℝ, x / (1 + x ^ 2) * h x)) *
        upperHalfPlaneOuter h z := by
  have hhC : Integrable (fun x ↦ (h x : ℂ)) := hh.ofReal
  have hd := upperHalfPlaneSchwarzIntegralFunNormalized_sub_upperHalfPlaneSchwarzIntegralFun
    hhC hz
  have hintegral : (∫ x : ℝ, (x : ℂ) / (1 + (x : ℂ) ^ 2) * (h x : ℂ)) =
      Complex.ofReal (∫ x : ℝ, x / (1 + x ^ 2) * h x) := by
    calc
      _ = ∫ x : ℝ, Complex.ofReal (x / (1 + x ^ 2) * h x) := by
        apply integral_congr_ae
        filter_upwards with x
        push_cast
        rfl
      _ = _ := integral_ofReal
  have hd' := hd.trans (congrArg (-(I / π) * ·) hintegral)
  rw [upperHalfPlaneOuterNormalized_def, upperHalfPlaneOuter_def, ← exp_add]
  congr 1
  exact eq_add_of_sub_eq hd'

/-- The normalized outer function is holomorphic on the upper half-plane. -/
theorem differentiableOn_upperHalfPlaneOuterNormalized (hh : Integrable h) :
    DifferentiableOn ℂ (upperHalfPlaneOuterNormalized h) upperHalfPlaneSet := by
  refine ((differentiableOn_upperHalfPlaneOuter
    (integrable_upperHalfPlanePoissonMeasure_of_integrable hh)).const_mul
      (exp (-(I / π) * Complex.ofReal (∫ x : ℝ, x / (1 + x ^ 2) * h x)))).congr fun z hz ↦ ?_
  exact upperHalfPlaneOuterNormalized_eq_mul_upperHalfPlaneOuter hh (ne_of_gt hz)

/-- The normalizing phase preserves the modulus. -/
theorem norm_upperHalfPlaneOuterNormalized (hh : Integrable h) {z : ℂ} (hz : z.im ≠ 0) :
    ‖upperHalfPlaneOuterNormalized h z‖ = ‖upperHalfPlaneOuter h z‖ := by
  rw [upperHalfPlaneOuterNormalized_eq_mul_upperHalfPlaneOuter hh hz, norm_mul, norm_exp]
  have hRe : (-(I / π) * Complex.ofReal (∫ x : ℝ, x / (1 + x ^ 2) * h x)).re = 0 := by
    rw [div_eq_mul_inv, ← ofReal_inv]
    simp [mul_assoc]
  rw [hRe, Real.exp_zero, one_mul]

/-- The normalized outer function tends to one as the imaginary part tends to infinity. -/
theorem tendsto_upperHalfPlaneOuterNormalized_of_tendsto_im
    (hh : Integrable h) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto (fun i ↦ (z i).im) l atTop) :
    Tendsto (fun i ↦ upperHalfPlaneOuterNormalized h (z i)) l (𝓝 1) := by
  have hhC : Integrable (fun x ↦ (h x : ℂ)) := hh.ofReal
  have hlim := (continuous_exp.tendsto (0 : ℂ)).comp
    (tendsto_upperHalfPlaneSchwarzIntegralFunNormalized_of_tendsto_im hhC hz)
  rw [exp_zero] at hlim
  simp only [upperHalfPlaneOuterNormalized_def]
  exact hlim

/-- In particular the normalized outer function tends to one along the positive imaginary axis. -/
theorem tendsto_upperHalfPlaneOuterNormalized_ofReal_mul_I (hh : Integrable h) :
    Tendsto (fun y : ℝ ↦ upperHalfPlaneOuterNormalized h ((y : ℂ) * I)) atTop (𝓝 1) := by
  refine tendsto_upperHalfPlaneOuterNormalized_of_tendsto_im hh ?_
  simp only [mul_I_im, ofReal_re]
  exact tendsto_id

/-- A zero-free holomorphic function with the Poisson extension of an integrable real function
as its logarithmic modulus is the normalized outer function if it tends to one along a filter
on which the imaginary part escapes to infinity. -/
theorem eqOn_upperHalfPlaneOuterNormalized_of_log (hh : Integrable h)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hF₀ : ∀ z ∈ upperHalfPlaneSet, F z ≠ 0)
    (hlog : ∀ z ∈ upperHalfPlaneSet,
      Real.log ‖F z‖ = ∫ x, upperHalfPlanePoissonKernel z x * h x)
    {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ}
    (hz : Tendsto (fun i ↦ (z i).im) l atTop)
    (hlim : Tendsto (fun i ↦ F (z i)) l (𝓝 1)) :
    EqOn F (upperHalfPlaneOuterNormalized h) upperHalfPlaneSet := by
  obtain ⟨c, -, hc⟩ := exists_eqOn_mul_upperHalfPlaneOuter_of_log
    (integrable_upperHalfPlanePoissonMeasure_of_integrable hh) hF hF₀ hlog
  let phase := exp (-(I / π) * Complex.ofReal (∫ x : ℝ, x / (1 + x ^ 2) * h x))
  have hphase : phase ≠ 0 := exp_ne_zero _
  have heq (w : ℂ) (hw : w ∈ upperHalfPlaneSet) :
      F w = (c / phase) * upperHalfPlaneOuterNormalized h w := by
    rw [hc hw, upperHalfPlaneOuterNormalized_eq_mul_upperHalfPlaneOuter hh (ne_of_gt hw)]
    -- Fold the normalizing phase to cancel it.
    change c * upperHalfPlaneOuter h w = (c / phase) * (phase * upperHalfPlaneOuter h w)
    rw [← mul_assoc, div_mul_cancel₀ c hphase]
  have hcLim : Tendsto (fun i ↦ F (z i)) l (𝓝 (c / phase)) := by
    have h := (tendsto_upperHalfPlaneOuterNormalized_of_tendsto_im hh hz).const_mul (c / phase)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hz.eventually_gt_atTop (0 : ℝ)] with i hi
    exact (heq (z i) hi).symm
  have hcEq := tendsto_nhds_unique hcLim hlim
  intro w hw
  rw [heq w hw, hcEq, one_mul]

end TauCeti
