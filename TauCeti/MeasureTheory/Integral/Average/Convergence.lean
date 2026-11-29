/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# Convergence of set averages under `L¹` convergence

If a family of functions `v i` integrable on a set `s` converges to `f` in `L¹(s)`, then their
set averages `⨍ x in s, v i x ∂μ` converge to `⨍ x in s, f x ∂μ`
(`TauCeti.tendsto_setAverage_of_L1`).
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

/-- If `v i → f` in `L¹(s)`, then the set averages `⨍ x in s, v i x ∂μ` converge to
`⨍ x in s, f x ∂μ`. -/
theorem tendsto_setAverage_of_L1 {X F ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X → F) {v : ι → X → F} {l : Filter ι}
    {s : Set X} (hvi : ∀ᶠ i in l, IntegrableOn (v i) s μ)
    (hv : Tendsto (fun i => eLpNorm (v i - f) 1 (μ.restrict s)) l (𝓝 0)) :
    Tendsto (fun i => ⨍ x in s, v i x ∂μ) l (𝓝 (⨍ x in s, f x ∂μ)) := by
  simpa only [setAverage_eq] using
    (tendsto_integral_of_L1' (μ := μ.restrict s) f hvi hv).const_smul (μ.real s)⁻¹

end TauCeti
