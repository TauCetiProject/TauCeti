/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.StripMeasure

/-!
# The billiard lift preserves `ds ⊗ sin δ dδ`: checks

Checks for `TauCeti.ConvexTable.measurePreserving_billiardLift`:

* the box `[0, 1] × ℝ` has measure `1 · ∫₀^π sin δ dδ = 2` for `ds ⊗ sin δ dδ`;
* for every convex table of class `C²` (for instance the circle, of class `C^∞`), the states whose
  next collision lies in `[0, 1] × ℝ` also have measure `2`.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableStripMeasure

/-- The box `[0, 1] × ℝ` has measure `2` for `ds ⊗ sin δ dδ`. -/
theorem volume_prod_sinAngleMeasure_Icc_prod_univ :
    (volume : Measure ℝ).prod sinAngleMeasure (Icc 0 1 ×ˢ univ) = 2 := by
  rw [Measure.prod_prod, Real.volume_Icc, sinAngleMeasure_univ]
  simp

/-- On a table of class `C²`, the states whose next collision lies in `[0, 1] × ℝ` have measure
`2` for `ds ⊗ sin δ dδ`. -/
example {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) (hk : 2 ≤ k) :
    (volume : Measure ℝ).prod sinAngleMeasure (T.billiardLift ⁻¹' (Icc 0 1 ×ˢ univ)) = 2 := by
  rw [(T.measurePreserving_billiardLift hk).measure_preimage
    (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet,
    volume_prod_sinAngleMeasure_Icc_prod_univ]

/-- On the circle of radius `R`, the same holds. -/
example (R : ℝ) [Fact (0 < 2 * Real.pi * R)] :
    (volume : Measure ℝ).prod sinAngleMeasure ((circle R).billiardLift ⁻¹' (Icc 0 1 ×ˢ univ)) =
      2 := by
  rw [((circle R).measurePreserving_billiardLift le_top).measure_preimage
    (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet,
    volume_prod_sinAngleMeasure_Icc_prod_univ]

end TauCeti.Examples.ConvexTableStripMeasure
