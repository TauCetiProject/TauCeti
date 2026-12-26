/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of derivatives on open sets

On an open set, a differentiable curve has an almost everywhere strongly measurable derivative
with respect to every restricted measure, even when its target normed space is not complete.
Unlike `aestronglyMeasurable_deriv`, the result uses differentiability on the open set rather than
completeness of the target. It uses `TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt`
for a family of translates of the zero extension.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

/-- The derivative of a function differentiable on an open set of a second-countable normed
field is almost everywhere strongly measurable for any measure restricted to the set. No
completeness of the target is required. -/
theorem DifferentiableOn.aestronglyMeasurable_deriv {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {μ : Measure 𝕜} {u : Set 𝕜} {f : 𝕜 → F} (hf : DifferentiableOn 𝕜 f u)
    (hu : IsOpen u) : AEStronglyMeasurable (deriv f) (μ.restrict u) := by
  -- Extend by zero outside the open set so that every translated curve is measurable.
  have hm (a : 𝕜) : AEStronglyMeasurable (fun x ↦ u.indicator f (x + a)) (μ.restrict u) := by
    have hr : AEStronglyMeasurable (u.indicator f)
        (Measure.map (fun x ↦ x + a) (μ.restrict u)) :=
      (aestronglyMeasurable_indicator_iff hu.measurableSet).mpr
        (hf.continuousOn.aestronglyMeasurable hu.measurableSet)
    simpa only [Function.comp_def] using hr.comp_measurable (measurable_id.add_const a)
  have hd (x : 𝕜) (hx : x ∈ u) :
      HasDerivAt (fun a ↦ u.indicator f (x + a)) (deriv f x) 0 := by
    apply HasDerivAt.comp_const_add
    simp only [add_zero]
    have heq : u.indicator f =ᶠ[𝓝 x] f := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact indicator_of_mem hy f
    exact ((hf x hx).differentiableAt (hu.mem_nhds hx)).hasDerivAt.congr_of_eventuallyEq heq
  refine (TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt
    (f := fun a x ↦ u.indicator f (x + a)) (θ := 0) (.of_forall hm) ?_).congr ?_
  · filter_upwards [self_mem_ae_restrict hu.measurableSet] with x hx
    exact (hd x hx).differentiableAt
  · filter_upwards [self_mem_ae_restrict hu.measurableSet] with x hx
    exact (hd x hx).deriv
