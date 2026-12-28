/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Probability.Moments.SubGaussian.Vector

/-!
# Sub-Gaussian variables under the embedding of a field into `ℂ`

Let `𝕜` be `ℝ` or `ℂ`. The canonical embedding `TauCeti.toComplexStarAlgHom 𝕜` into `ℂ` is a real
linear isometry, so it preserves directional sub-Gaussian bounds. This reduces statements on real or
complex sub-Gaussian variables to complex ones.

## Main results

* `TauCeti.IsSubgaussianVector.toComplexStarAlgHom`: the image of a sub-Gaussian variable is
  sub-Gaussian with the same proxy.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti

/-- The image in `ℂ` of a real or complex variable that is sub-Gaussian in every direction is
sub-Gaussian in every direction, with the same proxy. -/
theorem IsSubgaussianVector.toComplexStarAlgHom {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℝ≥0} {x : Ω → 𝕜} (hx : IsSubgaussianVector x K P) :
    IsSubgaussianVector (fun ω ↦ TauCeti.toComplexStarAlgHom 𝕜 (x ω)) K P :=
  hx.linearIsometry_comp ((TauCeti.toComplexStarAlgHom 𝕜).toAlgHom.toLinearMap.toLinearIsometry
    (isometry_toComplexStarAlgHom 𝕜))

end TauCeti
