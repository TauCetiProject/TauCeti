/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integrability of contour integrands

An absolutely continuous curve in `ℂ` has interval-integrable derivative. Multiplying that
derivative by a continuous function along the compact curve image therefore gives an
interval-integrable contour integrand. This file packages that conclusion for vector-valued
integrands over `ℂ`; a piecewise-`C¹` curve is absolutely continuous
(`TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval`).

The main theorem assumes continuity on the exact image `γ '' [[a, b]]`; a companion form accepts
continuity on any set containing that image.

## Main results

* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp` — `t ↦ deriv γ t • f (γ t)`
  is interval-integrable when `f` is continuous on the curve image.
* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp_of_mapsTo` — the same
  conclusion from continuity on an ambient set containing the curve.
* `IntervalIntegrable.norm_intervalIntegral_deriv_smul_le` — a norm bound by the integrated
  speed times a uniform bound on the trace, using `MeasureTheory.norm_integral_le_of_norm_le`.

The proof uses Mathlib's `IntervalIntegrable.smul_continuousOn`, after
`AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional` supplies
integrability of the velocity.
-/

public section

noncomputable section

namespace TauCeti.Contour

open MeasureTheory Set _root_.intervalIntegral
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {γ : ℝ → ℂ} {f : ℂ → E} {a b : ℝ}

/-- Along an absolutely continuous curve, the product of the curve velocity with a function
continuous on the curve image is interval-integrable. This is the vector-valued contour integrand
`t ↦ deriv γ t • f (γ t)`. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b :=
  hγ.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn
    (hf.comp hγ.continuousOn (mapsTo_image γ (uIcc a b)))

/-- Ambient-set form of `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp`: it
suffices for `f` to be continuous on a set `s` containing the curve image. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp_of_mapsTo
    {s : Set ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hf : ContinuousOn f s)
    (hγs : MapsTo γ (uIcc a b) s) :
    IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume a b :=
  hγ.intervalIntegrable_deriv_smul_comp (hf.mono (image_subset_iff.mpr hγs))

/-- If the velocity of `γ` is interval-integrable and `‖f‖ ≤ M` on its trace, then the norm
of the contour integral of `f` is bounded by the integrated speed times `M`. No continuity of
`f` is needed. -/
theorem _root_.IntervalIntegrable.norm_intervalIntegral_deriv_smul_le
    {M : ℝ} (hγ : IntervalIntegrable (deriv γ) volume a b)
    (hM : ∀ z ∈ γ '' uIcc a b, ‖f z‖ ≤ M) :
    ‖∫ t in a..b, deriv γ t • f (γ t)‖ ≤ (∫ t in Ι a b, ‖deriv γ t‖) * M := by
  have hbound : ∀ᵐ t ∂volume.restrict (Ι a b), ‖deriv γ t • f (γ t)‖ ≤ ‖deriv γ t‖ * M := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨t, uIoc_subset_uIcc ht, rfl⟩) (norm_nonneg _)
  rw [norm_integral_eq_norm_integral_uIoc, ← MeasureTheory.integral_mul_const]
  exact MeasureTheory.norm_integral_le_of_norm_le (hγ.norm.mul_const M).def' hbound

end TauCeti.Contour

end
