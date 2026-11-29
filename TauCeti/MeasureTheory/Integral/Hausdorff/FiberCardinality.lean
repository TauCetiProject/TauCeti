/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.FiberCardinality
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hausdorff measure counted with multiplicity

When a continuous map out of a locally compact second-countable Kolmogorov space is postcomposed
with a Lipschitz map, its integrated fiber cardinality increases by at most the
Lipschitz constant raised to the Hausdorff dimension. The estimate uses Euclidean-normalized
Hausdorff measure and applies to extended metric targets.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace LipschitzWith

/-- A Lipschitz map increases the (d)-dimensional volume counted with multiplicity
by at most its Lipschitz constant to the power (d). -/
theorem lintegral_toENNReal_encard_fiber_comp_le {X Y Z : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    {f : X → Y} (hf : Continuous f) (d : ℕ) :
    (∫⁻ z, (((g ∘ f) ⁻¹' {z}).encard : ℝ≥0∞) ∂μHE[d]) ≤
      (K : ℝ≥0∞) ^ d * (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[d]) :=
  hf.lintegral_toENNReal_encard_fiber_comp_le hg.continuous _ _ _
    (fun _ _ ↦ hg.lipschitzOnWith.euclideanHausdorffMeasure_image_le d)

end LipschitzWith
