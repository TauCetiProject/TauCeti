/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors.
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# Naturality of the Bochner dual pairing

The pointwise naturality formula for the integral pairing is already available
in `TauCeti.MeasureTheory.Function.Holder`.  This file bundles it as an
equality of continuous linear maps, which is the form needed for composing
duality maps.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

open MeasureTheory TauCeti

variable {𝕜 S X Y : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [q.HolderConjugate p]

/-- The pairing commutes with postcomposition by a bounded map on the target. -/
theorem bochnerDualMap_compLpL_naturality (T : X →L[𝕜] Y) :
    (ContinuousLinearMap.precomp 𝕜 (T.compLpL p μ)).comp
        (bochnerDualMap 𝕜 Y μ p q) =
      (bochnerDualMap 𝕜 X μ p q).comp ((T.precomp 𝕜).compLpL q μ) := by
  ext g f
  exact bochnerDualMap_apply_compLp T g f

end ContinuousLinearMap
