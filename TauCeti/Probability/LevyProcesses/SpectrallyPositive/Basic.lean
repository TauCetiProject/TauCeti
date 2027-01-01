/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.Probability.LevyProcesses.Subordinator
import TauCeti.Topology.Order.LeftRightLim

/-!
# Spectrally positive Lévy processes

A real process `X` on `(Ω, P)` is **spectrally positive** (`TauCeti.IsSpectrallyPositive`) when
it is a Lévy process whose paths almost surely have no negative jumps,
`Function.leftLim (fun s ↦ X s ω) t ≤ X t ω` at every time `t`, and whose paths are not almost
surely nondecreasing. The drift `t ↦ -c t` with `c > 0` is included. Bertoin and Kyprianou state
the theory for the dual process `-X`, which has no positive jumps; Bertoin excludes pure drifts
and Kyprianou excludes monotone paths. Such a process goes down only continuously, which is the
starting point of the fluctuation theory around its running infimum.

## Main results

* `TauCeti.IsLevyProcessInLaw.isSpectrallyPositive_of_ae_continuous`: a Lévy process in law with
  almost surely continuous paths that are not almost surely nondecreasing is spectrally positive.
* `TauCeti.IsSpectrallyPositive.const_mul`: a positive scalar multiple of a spectrally positive
  Lévy process is spectrally positive.
* `TauCeti.IsSpectrallyPositive.map_eval_Iio_zero_ne_zero`: if `X` is a spectrally positive Lévy
  process, then for each fixed nonzero time `t`, `X t` is negative with positive probability,
  `P.map (X t) (Iio 0) ≠ 0`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §8.1 (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, §VII.1 (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- A real process `X` on `(Ω, P)` is **spectrally positive** when it is a Lévy process whose paths
almost surely have no negative jumps, `X t⁻ ≤ X t` at every time `t`, and are not almost surely
nondecreasing. -/
structure IsSpectrallyPositive (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The process is a Lévy process. -/
  isLevyProcess : IsLevyProcess X P
  /-- Almost every path has no negative jumps: its left limit at any time is at most its value. -/
  ae_leftLim_le : ∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ X s ω) t ≤ X t ω
  /-- The paths are not almost surely nondecreasing: the process is not a subordinator. -/
  not_ae_monotone : ¬ ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω

/-- If a Lévy process in law has almost surely continuous paths and its paths are not almost surely
nondecreasing, then it is spectrally positive. -/
theorem IsLevyProcessInLaw.isSpectrallyPositive_of_ae_continuous (hX : IsLevyProcessInLaw X P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hm : ¬ ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) : IsSpectrallyPositive X P where
  isLevyProcess := ⟨hX, hc.mono fun _ h ↦ h.isCadlag⟩
  ae_leftLim_le := hc.mono fun _ h _ ↦ le_of_eq h.continuousWithinAt.leftLim_eq
  not_ae_monotone := hm

/-- A positive scalar multiple of a spectrally positive Lévy process is spectrally positive. -/
theorem IsSpectrallyPositive.const_mul (hX : IsSpectrallyPositive X P) {c : ℝ} (hc : 0 < c) :
    IsSpectrallyPositive (fun t ω ↦ c * X t ω) P where
  isLevyProcess := by simpa using hX.isLevyProcess.affine 0 c
  ae_leftLim_le := by
    have hlim (ω : Ω) (t : ℝ≥0) :
        Function.leftLim (fun s ↦ c * X s ω) t = c * Function.leftLim (fun s ↦ X s ω) t :=
      (Homeomorph.leftLim_comp (Homeomorph.mulLeft₀ c hc.ne') (fun s ↦ X s ω) t).trans
        (by rw [Homeomorph.coe_mulLeft₀])
    filter_upwards [hX.ae_leftLim_le] with ω hω t
    rw [hlim ω t]
    exact mul_le_mul_of_nonneg_left (hω t) hc.le
  not_ae_monotone := fun hm ↦ hX.not_ae_monotone <|
    hm.mono fun _ h s t hst ↦ le_of_mul_le_mul_left (h hst) hc

/-- Let `X` be a spectrally positive Lévy process. For each fixed nonzero time `t`, `X t` is
negative with positive probability. -/
theorem IsSpectrallyPositive.map_eval_Iio_zero_ne_zero (hX : IsSpectrallyPositive X P) {t : ℝ≥0}
    (ht : t ≠ 0) : P.map (X t) (Iio 0) ≠ 0 := fun h0 ↦
  hX.not_ae_monotone <| (hX.isLevyProcess.ae_monotone_iff_map_eval_Iio_zero_eq_zero ht).2 h0

end TauCeti
