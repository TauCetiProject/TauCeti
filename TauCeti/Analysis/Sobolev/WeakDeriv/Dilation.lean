/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# The weak chain rule for dilations

Let `E` be a finite-dimensional real normed space with an additive Haar measure. If `u` has weak
derivative `Du` on an open set `V` and `c ≠ 0`, then `x ↦ u (c x)` has weak derivative
`x ↦ c Du(c x)` on every open set which the dilation `x ↦ c x` maps into `V`. This is the case of
a dilation of the chain rule for continuous linear equivalences,
`TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv_of_isAddHaarMeasure`. It gives the behaviour of
weak derivatives under the scalings of a partial differential equation.

## Main declarations

* `TauCeti.HasWeakFDerivOn.comp_smul`: the weak chain rule for `x ↦ c x`.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The weak chain rule for dilations.** If `Du` is a weak derivative of `u` on `V` and `c ≠ 0`,
then `x ↦ c Du(c x)` is a weak derivative of `x ↦ u (c x)` on every open set mapped into `V` by
`x ↦ c x`. -/
theorem HasWeakFDerivOn.comp_smul {U V : Opens E} {u : E → F} {Du : E → E →L[ℝ] F} {c : ℝ}
    (hu : HasWeakFDerivOn μ V u Du) (hc : c ≠ 0) (hUV : MapsTo (c • ·) (U : Set E) V) :
    HasWeakFDerivOn μ U (fun x ↦ u (c • x)) fun x ↦ c • Du (c • x) := by
  set e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he (x : E) : e x = c • x := by
    rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  have h := hu.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e fun x hx ↦ by
    simpa only [he] using hUV hx
  convert h using 2 with x
  · simp only [Function.comp_apply, he]
  · ext v
    simp [he]

end TauCeti
