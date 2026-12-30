/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.WeakConvergence

/-!
# Convergence to a Lévy process on bounded intervals

Restricting a càdlàg path to `[0, T]` is not a continuous operation at the paths that jump at time
`T`. A Lévy process is almost surely continuous at every fixed time, so convergence in distribution
to a Lévy process in the Skorokhod space of the half-line passes to the restrictions to `[0, T]`,
for every `T`.

## Main results

* `MeasureTheory.TendstoInDistribution.cadlag_restrictUnit_levy`: if random càdlàg paths converge in
  distribution to a Lévy process, so do their rescaled restrictions to `[0, T]`, for every `T`.
-/

public section

open Filter MeasureTheory
open scoped NNReal

namespace TauCeti

/-- If random càdlàg paths converge in distribution, for the J1 topology, to a random path `Y` which
is a Lévy process, then their rescaled restrictions to `[0, T]` converge in distribution to that of
`Y`, for every `T`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.cadlag_restrictUnit_levy {ι : Type*}
    {L : Filter ι} {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ i, Ω i → Cadlag ℝ} {Y : Ω' → Cadlag ℝ}
    (h : TendstoInDistribution X L Y P P') (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P')
    (T : ℝ≥0) :
    TendstoInDistribution (fun i ω ↦ (X i ω).restrictUnit T) L (fun ω ↦ (Y ω).restrictUnit T)
      P P' :=
  h.cadlag_restrictUnit <|
    IsLevyProcess.ae_continuousAt ⟨hY, ae_of_all _ fun ω ↦ (Y ω).isCadlag⟩ T

end TauCeti
