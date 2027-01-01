/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected

/-!
# First passage of a spectrally positive Lévy process below a level

A spectrally positive Lévy process has no negative jumps, so it passes below a level only
continuously. We consider the coordinate process on the space of real càdlàg paths under a law for
which it is spectrally positive. Almost surely, at every finite first-passage time below a level
`-a` with `a ≥ 0`, the path and its running infimum are equal to `-a`
(`TauCeti.IsSpectrallyPositive.ae_apply_firstPassageBelow`). The exceptional null set does not
depend on `a`, so the statement also applies at random levels.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Corollary 3.13 and §8.1 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1 (for the dual process `-X`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- **Continuous passage of a spectrally positive Lévy process.** Almost surely, for every `a ≥ 0`
whose level `-a` the path passes strictly below, the path and its running infimum are equal to `-a`
at the first-passage time. For `a < 0` this fails, since the path starts at `0 < -a`, so that its
first-passage time is `0`. -/
theorem IsSpectrallyPositive.ae_apply_firstPassageBelow {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive Cadlag.coord Q) :
    ∀ᵐ x ∂Q, ∀ a : ℝ, 0 ≤ a → Cadlag.firstPassageBelow a x ≠ ⊤ →
      x (Cadlag.firstPassageBelow a x).toNNReal = -a ∧
        Cadlag.runningInf x (Cadlag.firstPassageBelow a x).toNNReal = -a := by
  rw [Cadlag.coord_def] at hQ
  filter_upwards [hQ.ae_leftLim_le, hQ.isLevyProcess.ae_eval_zero] with x hx h0 a ha h
  have hpass := Cadlag.apply_firstPassageBelow (hx _) (by simpa [h0] using ha) h
  exact ⟨hpass, (Cadlag.runningInf_firstPassageBelow a x).trans hpass⟩

end TauCeti
