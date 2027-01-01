/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
public import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# The mean value property for harmonic functions on Riemann surfaces

For a complete normed space `F`, a harmonic function `f : X → F` on a Riemann surface satisfies the
planar mean value property in the preferred chart at each point `x` on all sufficiently small
circles around `x`: the circle average of the preferred-chart representative
`f ∘ (chartAt ℂ x).symm` equals `f x`.

The planar harmonicity of the chart representative comes from
`TauCeti.RiemannSurface.HarmonicAt.exists_ball_harmonicOnNhd`, and the mean value property is
Mathlib's `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` applied to it.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt.exists_circleAverage_eq`: a function harmonic at `x` obeys
  the mean value property in the preferred chart at `x` on all small enough circles.

## References

* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 4, Section 6.1.
* L. C. Evans, *Partial Differential Equations*, Chapter 2, Section 2.2.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : X → F} {U : Set X} {x : X}

/-- **Local mean value property.** A function harmonic at `x` on a Riemann surface satisfies the
planar mean value property in the preferred chart at `x` on all circles of sufficiently small
radius around `x`. -/
theorem HarmonicAt.exists_circleAverage_eq [CompleteSpace F]
    (hf : HarmonicAt f x) :
    ∃ r > 0, ∀ R : ℝ, |R| < r →
      Real.circleAverage (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) R = f x := by
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  obtain ⟨r, hr, -, hharm⟩ := hf.exists_ball_harmonicOnNhd
  refine ⟨r, hr, fun R hR => ?_⟩
  have h := (hharm.mono (Metric.closedBall_subset_ball hR)).circleAverage_eq
  simpa only [Function.comp_apply, (chartAt ℂ x).left_inv hx] using h

end TauCeti.RiemannSurface
