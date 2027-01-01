/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected

/-!
# The running infimum of a spectrally positive Lévy process

Under the law on the Skorokhod space of a spectrally positive Lévy process, the running infimum
`I t = inf_{s ≤ t} x s` is almost surely a continuous function of time
(`TauCeti.IsSpectrallyPositive.ae_continuous_runningInf`): a jump of `I` would need a negative jump
of the path. The continuity of `I` is used to take `-I` as a local time at `0` of the process
reflected at its infimum.

## References

* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1 (for the dual process `-X`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- Under the law `Q` of a spectrally positive Lévy process on the Skorokhod space, the running
infimum of almost every path is a continuous function of time. -/
theorem IsSpectrallyPositive.ae_continuous_runningInf {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive Cadlag.coord Q) :
    ∀ᵐ x ∂Q, Continuous (Cadlag.runningInf x) := by
  rw [Cadlag.coord_def] at hQ
  exact hQ.ae_leftLim_le.mono fun _ ↦ Cadlag.continuous_runningInf_of_forall_leftLim_le

end TauCeti
