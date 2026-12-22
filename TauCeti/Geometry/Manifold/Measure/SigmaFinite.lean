/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# σ-finiteness of measures on manifolds

A second-countable manifold modelled on a finite-dimensional space over a locally compact field is
σ-compact, so a measure on it that is finite on compact sets is σ-finite
(`TauCeti.Manifold.sigmaFinite_of_isFiniteMeasureOnCompacts`). This is not an instance: the model
with corners, through which local compactness is found, does not appear in the conclusion.
-/

public section

open MeasureTheory

namespace TauCeti.Manifold

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [SecondCountableTopology M] [MeasurableSpace M]

/-- On a second-countable manifold modelled on a finite-dimensional space over a locally compact
field, a measure that is finite on compact sets is `σ`-finite. -/
theorem sigmaFinite_of_isFiniteMeasureOnCompacts (I : ModelWithCorners 𝕜 E H) (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  have := _root_.Manifold.locallyCompact_of_finiteDimensional (M := M) I
  infer_instance

end TauCeti.Manifold
