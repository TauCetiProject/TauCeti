/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.RunningInfMeasure
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.RunningInf

/-!
# The local time at the infimum of a spectrally positive Lévy process

Let the coordinate process `X` on the space of real càdlàg paths be a spectrally positive Lévy
process, with running infimum `I`. Then `-I` is a local time at `0` of the reflected process
`X - I`. It is nondecreasing and, almost surely, continuous. It increases only at times at which
`X = I`: its Stieltjes measure `d(-I)` (`TauCeti.Cadlag.runningInfMeasure`) has no atoms and is
carried by these times. Its right-continuous inverse is the first-passage time `T a` of `X` below
`-a` (`TauCeti.IsSpectrallyPositive.runningInf_isLocalTime`). At each time `T a`, when finite, the
pair of `X - I` and of the increments of `-I` starts afresh; this holds for every Lévy process
(`TauCeti.IsLevyProcessInLaw.reflected_runningInf_strongMarkov_firstPassageBelow`).

A local time is defined up to a positive constant. Here it is `-I` itself, so that its inverse is
`T`. The excursions of `X - I` away from `0` are indexed by this local time.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, p. 21.
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Theorem VII.1 (for the dual process `-X`).
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §§6.1 and 8.1 (for the dual process `-X`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- **Minus the running infimum is a local time at `0` of the reflected process.** Under the law `Q`
of a spectrally positive Lévy process on the Skorokhod space, almost every path `x`, with running
infimum `I`, has the following properties.

* `I` is continuous.
* If `I t < I s`, then `x` equals `I` at some time of `(s, t]`.
* The Stieltjes measure `d(-I)` gives mass `I s - I t` to `(s, t]`, has no atoms, and gives no mass
  to the times at which `x` differs from `I`.
* The first-passage time of `x` below `-a` is `inf {t | a < -I t}`, for every real `a`. -/
theorem IsSpectrallyPositive.runningInf_isLocalTime {Q : Measure (Cadlag ℝ)}
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) :
    ∀ᵐ x ∂Q, Continuous (Cadlag.runningInf x) ∧
      (∀ s t, Cadlag.runningInf x t < Cadlag.runningInf x s →
        ∃ u ∈ Ioc s t, Cadlag.reflected x u = 0) ∧
      ((∀ s t, Cadlag.runningInfMeasure x (Ioc s t) =
          ENNReal.ofReal (Cadlag.runningInf x s - Cadlag.runningInf x t)) ∧
        (∀ t, Cadlag.runningInfMeasure x {t} = 0) ∧
        Cadlag.runningInfMeasure x {u | Cadlag.reflected x u ≠ 0} = 0) ∧
      ∀ a, Cadlag.firstPassageBelow a x =
        ⨅ (t : ℝ≥0) (_ : a < -Cadlag.runningInf x t), (t : ℝ≥0∞) := by
  filter_upwards [hQ.ae_continuous_runningInf] with x hx
  exact ⟨hx, fun _ _ ↦ Cadlag.exists_reflected_eq_zero_of_runningInf_lt,
    ⟨x.runningInfMeasure_Ioc, (Cadlag.nullSingletonClass_runningInfMeasure hx).measure_singleton,
      ae_iff.mp x.ae_reflected_eq_zero⟩, fun a ↦ Cadlag.firstPassageBelow_eq_iInf_runningInf a x⟩

end TauCeti
