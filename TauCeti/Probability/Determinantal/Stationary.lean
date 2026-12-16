/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Stationary
public import TauCeti.Probability.Determinantal.PointProcess

/-!
# Determinantal point processes with a stationary kernel

A *stationary kernel* `(x, y) ↦ C₀ (x - y)` (`TauCeti.stationaryKernel`) has the constant
diagonal `C₀ 0`; so a determinantal point process whose kernel is stationary has intensity
`C₀(0)` times the reference measure.

## Main declarations

* `TauCeti.IsDeterminantal.intensity_stationary`: a determinantal point process with stationary
  kernel `C₀ (x - y)` with respect to `μ` has intensity measure `Re C₀(0) • μ`.

## References

* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, (3.1), p. 861.
-/

public section

open MeasureTheory

namespace TauCeti

/-- **The intensity of a determinantal point process with a stationary kernel**: if `N` is
determinantal with the stationary kernel `C₀ (x - y)` with respect to a σ-finite measure `μ`, its
intensity measure is `Re C₀(0) • μ`, where `Re C₀(0)` is read through `ENNReal.ofReal` (so a
negative real part gives the zero measure). -/
theorem IsDeterminantal.intensity_stationary {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [AddGroup S] [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] {P : Measure Ω} {N : Ω → PointMeasure S} {C₀ : S → 𝕜}
    {μ : Measure S} [SigmaFinite μ] (h : IsDeterminantal P N (stationaryKernel C₀) μ) :
    Measure.intensity P (fun ω ↦ (N ω : Measure S)) =
      ENNReal.ofReal (RCLike.re (C₀ 0)) • μ := by
  rw [h.intensity_eq_withDensity]
  simp only [stationaryKernel_apply, sub_self, withDensity_const]

end TauCeti
