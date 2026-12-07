/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Basic

/-!
# Vanishing orders under a negative point twist

A section vanishing at the twisting point defines a section of the negative twist.
Its preferred chart reading at the twisting point is the divided difference. If the
original reading is analytic there, the analytic order decreases by one at the twisting
point. It is unchanged at all other points. Extended natural orders record the case of
an identically zero germ.

This is the local order calculation for the point-twist step in the Riemann–Roch
argument for Cauchy–Riemann operators.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10.
-/

public section

open Bundle Filter Topology

namespace TauCeti

variable {X F : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]
  {σ : ∀ z, E z} {x y : X}

/-- At the twisting point, the quotient section is read as the divided difference of the
original section in the preferred chart. -/
theorem preferredChartReading_negPointTwistOfZero_eventuallyEq_dslope (hσx : σ x = 0) :
    preferredChartReading ℂ F (negPointTwistOfZero F x σ) x =ᶠ[𝓝 (chartAt ℂ x x)]
      dslope (preferredChartReading ℂ F σ x) (chartAt ℂ x x) := by
  have hbase : x ∈ (negPointTwistCore F E x).baseSet (x, true) :=
    mem_signedPointTwistCore_baseSet.2 ⟨mem_baseSet_trivializationAt F E x, by simp⟩
  filter_upwards [chart_target_mem_nhds ℂ x, (chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)
    (((negPointTwistCore F E x).isOpen_baseSet _).mem_nhds hbase)] with z hz hz'
  rw [preferredChartReading_apply, signedPointTwistCore_trivializationAt_self,
    negPointTwistCore_localTriv_negPointTwistOfZero hσx hz', (chartAt ℂ x).right_inv hz]

/-- Away from the twisting point, the preferred readings of the quotient section and the
original section agree locally. -/
theorem preferredChartReading_negPointTwistOfZero_eventuallyEq_of_ne (hy : y ≠ x) :
    preferredChartReading ℂ F (negPointTwistOfZero F x σ) y =ᶠ[𝓝 (chartAt ℂ y y)]
      preferredChartReading ℂ F σ y := by
  have hbase : y ∈ (negPointTwistCore F E x).baseSet (y, false) :=
    mem_signedPointTwistCore_baseSet.2 ⟨mem_baseSet_trivializationAt F E y, by simpa using hy⟩
  filter_upwards [(chartAt ℂ y).tendsto_symm (mem_chart_source ℂ y)
    (((negPointTwistCore F E x).isOpen_baseSet _).mem_nhds hbase)] with z hz
  rw [preferredChartReading_apply, signedPointTwistCore_trivializationAt_of_ne hy,
    negPointTwistCore_localTriv_negPointTwistOfZero_of_ne hz, preferredChartReading_apply]

/-- A negative point twist of a section vanishing at the twisting point preserves analyticity of
its preferred chart reading at every point. -/
theorem analyticAt_preferredChartReading_negPointTwistOfZero (hσx : σ x = 0)
    (hσ : AnalyticAt ℂ (preferredChartReading ℂ F σ y) (chartAt ℂ y y)) :
    AnalyticAt ℂ (preferredChartReading ℂ F (negPointTwistOfZero F x σ) y)
      (chartAt ℂ y y) := by
  by_cases hy : y = x
  · subst y
    exact (hσ.dslope _).congr
      (preferredChartReading_negPointTwistOfZero_eventuallyEq_dslope hσx).symm
  · exact hσ.congr (preferredChartReading_negPointTwistOfZero_eventuallyEq_of_ne hy).symm

/-- For a section vanishing at the twisting point whose preferred chart reading is analytic
there, adding one to the quotient section's analytic order gives the original order.
This includes the case of an identically zero germ. -/
theorem analyticOrderAt_preferredChartReading_negPointTwistOfZero_add_one (hσx : σ x = 0)
    (hσ : AnalyticAt ℂ (preferredChartReading ℂ F σ x) (chartAt ℂ x x)) :
    analyticOrderAt (preferredChartReading ℂ F (negPointTwistOfZero F x σ) x) (chartAt ℂ x x)
        + 1 =
      analyticOrderAt (preferredChartReading ℂ F σ x) (chartAt ℂ x x) := by
  rw [analyticOrderAt_congr (preferredChartReading_negPointTwistOfZero_eventuallyEq_dslope hσx)]
  exact hσ.analyticOrderAt_dslope_add_one (preferredChartReading_chartAt_self ℂ ℂ F hσx)

/-- A negative point twist preserves the analytic order at every other point. -/
theorem analyticOrderAt_preferredChartReading_negPointTwistOfZero_of_ne (hy : y ≠ x) :
    analyticOrderAt (preferredChartReading ℂ F (negPointTwistOfZero F x σ) y) (chartAt ℂ y y) =
      analyticOrderAt (preferredChartReading ℂ F σ y) (chartAt ℂ y y) :=
  analyticOrderAt_congr (preferredChartReading_negPointTwistOfZero_eventuallyEq_of_ne hy)

end TauCeti
