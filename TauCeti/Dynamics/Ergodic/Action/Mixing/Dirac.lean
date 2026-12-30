/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Dynamics.Ergodic.Action.Mixing

/-!
# Invariant point masses are mixing

Under an invariant point mass `δ_x` every measurable set has measure `0` or `1`, and both `B` and
its preimages have the same measure, so the correlations `δ_x(A ∩ (m • ·)⁻¹' B)` are constantly
`δ_x(A) δ_x(B)`: the action is mixing along every filter (`TauCeti.mixingAlong_dirac`). This
strengthens `TauCeti.ergodicSMul_dirac`.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti

variable {M X : Type*} [SMul M X] [MeasurableSpace X] [MeasurableConstSMul M X]

/-- **Invariant point masses are mixing** along every filter. -/
@[to_additive addMixingAlong_dirac /-- **Invariant point masses are mixing** along every
filter. -/]
theorem mixingAlong_dirac (x : X) [SMulInvariantMeasure M X (Measure.dirac x)] (l : Filter M) :
    MixingAlong M X (Measure.dirac x) l := by
  refine mixingAlong_iff.2 fun A B hA hB ↦ tendsto_const_nhds.congr fun m ↦ ?_
  have hBm : MeasurableSet ((m • ·) ⁻¹' B) := hB.preimage (measurable_const_smul m)
  rw [← (measurePreserving_smul m (Measure.dirac x)).measureReal_preimage hB.nullMeasurableSet,
    Measure.dirac_real_apply₀ x hA.nullMeasurableSet,
    Measure.dirac_real_apply₀ x hBm.nullMeasurableSet,
    Measure.dirac_real_apply₀ x (hA.inter hBm).nullMeasurableSet, inter_indicator_one,
    Pi.mul_apply]

end TauCeti
