/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Sampling.ControlVariates

/-!
# Duplicate control variables

Using two copies of the response as controls gives a singular covariance matrix. The normal
equations still certify an attainable minimum of zero for every square-integrable response.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace TauCeti.Examples

/-- Two identical controls admit an optimal allocation with all the weight on one copy. -/
theorem isLeast_variance_duplicate_controls {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    IsLeast (Set.range fun a : Bool → ℝ ↦ variance (Y - ∑ i, fun ω ↦ a i * Y ω) P) 0 ∧
      variance (Y - ∑ i : Bool, fun ω ↦ (if i then (1 : ℝ) else 0) * Y ω) P = 0 := by
  let b := fun i : Bool ↦ if i then (1 : ℝ) else 0
  have he : controlCovMatrix P (fun _ : Bool ↦ Y) *ᵥ b = fun _ ↦ covariance Y Y P := by
    funext i
    simp [Matrix.mulVec, dotProduct, b]
  simpa [dotProduct, Fintype.sum_bool, b, covariance_self hY.aemeasurable] using
    isLeast_variance_sub_controls_of_mulVec hY (fun _ : Bool ↦ hY) he

end TauCeti.Examples
