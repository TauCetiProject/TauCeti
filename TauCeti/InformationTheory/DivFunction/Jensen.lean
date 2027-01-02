/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.InformationTheory.DivFunction.Basic

import TauCeti.MeasureTheory.Function.ConditionalLExpectation.Jensen

/-!
# Jensen's inequality for divergence functions

For a divergence function `f`, a probability measure `μ` and a function `g` with values in `[0, ∞]`
such that `f ∘ g` is a.e. measurable, `f (∫⁻ g dμ) ≤ ∫⁻ f ∘ g dμ`. Neither `f` nor `g` has to be
finite or integrable. This is the case of a divergence function in `ConvexOn.map_lintegral_le`,
Jensen's inequality for convex, lower semicontinuous functions with values in `[0, ∞]`.

For finite measures `μ ≪ ν` with `ν ≠ 0`, applied to the density `dμ/dν`, this bounds the
`f`-divergence of `μ` and `ν` from below by a function of the masses of the two measures. Without
`μ ≪ ν`, the density only sees the mass of the absolutely continuous part of `μ`.

## Main statements

* `TauCeti.DivFunction.map_lintegral_le`: Jensen's inequality for a probability measure.
* `TauCeti.DivFunction.map_laverage_le`: Jensen's inequality for averages with respect to a finite
  nonzero measure.

## Provenance

The statements are adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, theorems
`DivFunction.map_lintegral_le` and `DivFunction.map_laverage_le`, which assume that `g` is a.e.
measurable and that its mean is finite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace DivFunction

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : DivFunction} {g : X → ℝ≥0∞}

/-- **Jensen's inequality** for a divergence function and a probability measure: the case of
`ConvexOn.map_lintegral_le` in which the convex function is a divergence function. The mean of `g`
may be infinite, and only `f ∘ g` has to be a.e. measurable. -/
theorem map_lintegral_le [IsProbabilityMeasure μ] (hfg : AEMeasurable (fun x ↦ f (g x)) μ) :
    f (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f (g x) ∂μ :=
  f.convexOn.map_lintegral_le (f.continuous.lowerSemicontinuous.lowerSemicontinuousOn _)
    isClosed_univ hfg (.of_forall fun _ ↦ mem_univ _)

/-- **Jensen's inequality** for a divergence function and averages with respect to a finite nonzero
measure. The average of `g` may be infinite, and only `f ∘ g` has to be a.e. measurable. -/
theorem map_laverage_le [IsFiniteMeasure μ] [NeZero μ]
    (hfg : AEMeasurable (fun x ↦ f (g x)) μ) :
    f (⨍⁻ x, g x ∂μ) ≤ ⨍⁻ x, f (g x) ∂μ := by
  rw [laverage_eq', laverage_eq']
  exact map_lintegral_le (hfg.smul_measure _)

end DivFunction

end TauCeti
