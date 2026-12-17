/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Normed.Lp.Infty

/-!
# Integrals of bounded real functions

For a bounded real function `v : TauCeti.BoundedFn S`, this file records two basic facts about
integrating `v` against a measure on `S`:

* `TauCeti.BoundedFn.abs_integral_le_norm`: against a probability measure, the absolute value of
  the integral of `v` is at most the sup norm `‖v‖`;
* `TauCeti.BoundedFn.integrable`: on a countable space with measurable singletons, `v` is
  integrable for every finite measure.

They are the estimates through which Markov decision processes on countable state spaces
integrate bounded value functions against transition laws and state kernels.
-/

public section

open MeasureTheory

namespace TauCeti.BoundedFn

variable {S : Type*} [MeasurableSpace S]

/-- The integral of a bounded function against a probability measure is bounded by its sup
norm. -/
theorem abs_integral_le_norm (v : BoundedFn S) (μ : Measure S) [IsProbabilityMeasure μ] :
    |∫ t, v t ∂μ| ≤ ‖v‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun t => lp.norm_apply_le_norm ENNReal.top_ne_zero v t)

/-- On a countable space with measurable singletons, every bounded function is integrable for
every finite measure. -/
theorem integrable [Countable S] [MeasurableSingletonClass S] (v : BoundedFn S) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable v μ :=
  Integrable.of_bound (measurable_of_countable v).aestronglyMeasurable ‖v‖
    (Filter.Eventually.of_forall fun t => lp.norm_apply_le_norm ENNReal.top_ne_zero v t)

end TauCeti.BoundedFn
