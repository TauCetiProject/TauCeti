/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth functions read in an extended chart

A `C^n` function on a `C^n` manifold with values in a normed space, composed with the inverse of an
extended chart, is `C^n` on the target of the chart, as a function on the model vector space.

## Main results

* `ContMDiff.contDiffOn_comp_extChartAt_symm`: the statement above.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} [IsManifold I n M]

/-- A `C^n` function read in an extended chart is `C^n` on the chart target. -/
theorem ContMDiff.contDiffOn_comp_extChartAt_symm {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) n f)
    (x : M) : ContDiffOn 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
  (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
