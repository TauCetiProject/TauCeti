/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Jensen's inequality for zigzag-concave functions of simple increments

For a mean-zero simple random vector `d` on a probability space, zigzag concavity gives
`∫ U (x + d) (y + c • d) ≤ U x y` whenever `‖c‖ = 1`. The increment can have arbitrary atom
masses. No continuity or measurability of `U` is assumed: its composition with a simple
increment is itself simple. This is the one-step integral inequality used to telescope
Burkholder certificates along simple martingales and their sign transforms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 329–332.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped BigOperators

variable {𝕂 E Ω : Type*} [NormedField 𝕂] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕂 E] [CompleteSpace E] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : E → E → ℝ}

/-- The expected value of a zigzag-concave function decreases under a simple mean-zero
increment and its scalar sign transform. No regularity of `U` is required. -/
theorem ZigzagConcave.integral_simpleFunc_le (hU : ZigzagConcave 𝕂 U) (d : SimpleFunc Ω E)
    (hd : ∫ ω, d ω ∂μ = 0) (x y : E) {c : 𝕂} (hc : ‖c‖ = 1) :
    ∫ ω, U (x + d ω) (y + c • d ω) ∂μ ≤ U x y := by
  classical
  let w : E → ℝ := fun z ↦ μ.real (d ⁻¹' {z})
  have hw₁ : ∑ z ∈ d.range, w z = 1 := by
    simpa only [w, SimpleFunc.coe_range, preimage_range, probReal_univ] using
      sum_measureReal_preimage_singleton (μ := μ) d.range (fun z _ ↦ d.measurableSet_fiber z)
  have hz : ∑ z ∈ d.range, w z • z = 0 := by
    rwa [d.integral_eq_sum d.integrable_of_isFiniteMeasure] at hd
  have hsum := hU.sum_le d.range w id (fun _ _ ↦ measureReal_nonneg) hw₁ hz x y hc
  -- Center the function so that V 0 = 0 and SimpleFunc.map_integral applies.
  let V : E → ℝ := fun z ↦ U (x + z) (y + c • z) - U x y
  have hV : V 0 = 0 := by simp [V]
  have hint : ∫ ω, V (d ω) ∂μ = ∑ z ∈ d.range, w z * V z := by
    calc
      _ = (d.map V).integral μ := by
        simpa only [SimpleFunc.map_apply] using
          ((d.map V).integral_eq_integral (d.map V).integrable_of_isFiniteMeasure).symm
      _ = _ := by
        simpa only [smul_eq_mul] using
          d.map_integral V d.integrable_of_isFiniteMeasure hV
  have hnonpos : ∫ ω, V (d ω) ∂μ ≤ 0 := by
    rw [hint]
    simp only [V, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul]
    exact sub_nonpos.mpr hsum
  have hUi : Integrable (fun ω ↦ U (x + d ω) (y + c • d ω)) μ :=
    (d.map (fun z ↦ U (x + z) (y + c • z))).integrable_of_isFiniteMeasure
  simpa only [V, integral_sub hUi (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_nonpos] using hnonpos

end TauCeti
