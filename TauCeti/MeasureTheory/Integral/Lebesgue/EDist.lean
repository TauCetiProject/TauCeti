/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

/-!
# Passing an integrated distance bound to the limit

`TauCeti.lintegral_edist_le_of_tendsto` passes an eventual bound on the lower integral of
the distance to a fixed function through convergence in integrated distance. Taking the
measure to be a restriction gives the corresponding bound on any set.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

/-- If the integrated distance from `g` to `f i` is eventually at most `η` and the integrated
distance from `f i` to `v` tends to zero, then the integrated distance from `g` to `v` is at
most `η`. -/
theorem lintegral_edist_le_of_tendsto {α β ι : Type*} [MeasurableSpace α] [PseudoEMetricSpace β]
    {μ : Measure α} {g v : α → β} {f : ι → α → β} {l : Filter ι} [l.NeBot] {η : ℝ≥0∞}
    (hg : AEStronglyMeasurable g μ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hη : ∀ᶠ i in l, ∫⁻ x, edist (g x) (f i x) ∂μ ≤ η)
    (hv : Tendsto (fun i => ∫⁻ x, edist (f i x) (v x) ∂μ) l (𝓝 0)) :
    ∫⁻ x, edist (g x) (v x) ∂μ ≤ η := by
  refine ge_of_tendsto (by simpa using hv.const_add η) (hη.mono fun i hi => ?_)
  calc ∫⁻ x, edist (g x) (v x) ∂μ
      ≤ ∫⁻ x, edist (g x) (f i x) ∂μ + ∫⁻ x, edist (f i x) (v x) ∂μ :=
        (lintegral_mono fun x => edist_triangle (g x) (f i x) (v x)).trans_eq
          (lintegral_add_left' (hg.edist (hf i)) _)
    _ ≤ _ := add_le_add_left hi _

end TauCeti
