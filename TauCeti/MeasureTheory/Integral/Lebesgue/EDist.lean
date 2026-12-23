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

/-- The integrated triangle inequality with a common second argument, for pseudo-emetric
targets. Only the first function and the intermediate function need to be measurable a.e. -/
theorem lintegral_edist_triangle_right {α β : Type*} [MeasurableSpace α] [PseudoEMetricSpace β]
    {μ : Measure α} {f g h : α → β} (hf : AEStronglyMeasurable f μ)
    (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, edist (f x) (g x) ∂μ ≤ ∫⁻ x, edist (f x) (h x) ∂μ + ∫⁻ x, edist (g x) (h x) ∂μ :=
  (lintegral_mono fun x => edist_triangle_right (f x) (g x) (h x)).trans_eq
    (lintegral_add_left' (hf.edist hh) _)

/-- If the integrated distance from `g` to `f i` is eventually at most `η` and the integrated
distance from `f i` to `v` tends to zero, then the integrated distance from `g` to `v` is at
most `η`. -/
theorem lintegral_edist_le_of_tendsto {α β ι : Type*} [MeasurableSpace α] [PseudoEMetricSpace β]
    {μ : Measure α} {g v : α → β} {f : ι → α → β} {l : Filter ι} [l.NeBot] {η : ℝ≥0∞}
    (hg : AEStronglyMeasurable g μ) (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hη : ∀ᶠ i in l, ∫⁻ x, edist (g x) (f i x) ∂μ ≤ η)
    (hv : Tendsto (fun i => ∫⁻ x, edist (f i x) (v x) ∂μ) l (𝓝 0)) :
    ∫⁻ x, edist (g x) (v x) ∂μ ≤ η := by
  refine ge_of_tendsto (by simpa using hv.const_add η) ((hf.and hη).mono fun i hi => ?_)
  exact (lintegral_edist_triangle_right hg hi.1).trans
    (add_le_add hi.2 (lintegral_mono fun x => (edist_comm _ _).le))

end TauCeti
