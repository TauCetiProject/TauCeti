/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.ReflectFrom
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.Stopping

/-!
# The strong Markov property of a Lévy process reflected at its running infimum

Let the random càdlàg path `Y` be a Lévy process, `I` its running infimum and `Y - I` the path
reflected at its running infimum (`TauCeti.Cadlag.reflected`). After a time `τ`, the reflected path
is the restarted path `t ↦ Y (τ + t) - Y τ` reflected from the current height `Y τ - I τ`
(`TauCeti.Cadlag.reflected_add`). Let `Y` be adapted to a filtration `ℱ` with every increment
`Y t - Y s`, `s ≤ t`, independent of `ℱ s`, and let `τ` be an almost surely finite stopping time of
`ℱ`. Then the restarted path is independent of the past at `τ` and has the law of `Y`. Hence `Y - I`
is a strong Markov process: given the past at `τ`, the path of `Y - I` after `τ` is distributed as a
copy of `Y` reflected from the height `Y τ - I τ` (`TauCeti.Cadlag.reflectFrom`). Where this height
is `0`, as at the first-passage times below a level, `Y - I` starts afresh.

This holds for every Lévy process. It is mostly used when `Y` is spectrally positive, that is, has
no negative jumps and is not a subordinator: then `-I` is almost surely continuous and serves as a
local time at `0` of `Y - I`.

## Main results

* `TauCeti.IsLevyProcessInLaw.reflected_strongMarkov`: the strong Markov property of `Y - I`.
* `TauCeti.IsLevyProcessInLaw.reflected_strongMarkov_of_eq_zero`: on an event of the past where
  `Y - I` vanishes at `τ`, the path of `Y - I` after `τ` is a copy of `Y - I` independent of the
  past.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, p. 20.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Proposition VI.1 (for the dual
  process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}

/-- **The strong Markov property of a Lévy process reflected at its running infimum.** Let the
random càdlàg path `Y`, adapted to `ℱ`, be a Lévy process in law with every increment `Y t - Y s`,
`s ≤ t`, independent of `ℱ s`, and let `τ` be an almost surely finite stopping time of `ℱ`. On every
event `A` of the σ-algebra of `τ`, the integral of a nonnegative measurable function `G` of the
reflected path after `τ` is that of `G` of an independent copy of `Y` reflected from the height of
the reflected path at `τ`. Where `τ = ⊤`, the fixed time `(⊤ : WithTop ℝ≥0).untopA` replaces
`τ`. -/
theorem reflected_strongMarkov (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, G (fun t ↦ Cadlag.reflected (Y ω) ((τ ω).untopA + t)) ∂P =
      ∫⁻ ω in A, ∫⁻ ω', G (Cadlag.reflectFrom (Cadlag.reflected (Y ω) (τ ω).untopA) (Y ω'))
        ∂P ∂P := by
  -- The height of the reflected path at `τ` belongs to the past at `τ`.
  have hZ : Measurable[hτ.measurableSpace] fun ω ↦ Cadlag.reflected (Y ω) (τ ω).untopA := by
    simpa +unfoldPartialApp only [stoppedValue] using measurable_stoppedValue
      (hℱ.adapted.cadlag_reflected.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (Cadlag.reflected (Y ω)).isCadlag.isRightContinuous) hτ
  have hf : Measurable fun p : ℝ × Cadlag ℝ ↦ G (Cadlag.reflectFrom p.1 p.2) :=
    hG.comp <| .of_eval fun t ↦ (Cadlag.measurable_eval t).comp Cadlag.measurable_reflectFrom₂
  -- `τ` is also a stopping time of the right-continuous hull, with a larger σ-algebra.
  have hle := hτ.measurableSpace_mono_filtration ℱ.le_rightCont
  simpa only [Cadlag.reflected_add] using hY.setLIntegral_prodMk_restart hℱ hindep
    (hτ.mono_filtration ℱ.le_rightCont) hfin (hZ.mono hle le_rfl) (hle A hA) hf

/-- **The reflected process starts afresh from its zeros.** Under the hypotheses of
`TauCeti.IsLevyProcessInLaw.reflected_strongMarkov`, suppose that the reflected path vanishes at `τ`
almost surely on the event `A` of the σ-algebra of `τ`. Then the integral over `A` of a nonnegative
measurable function `G` of the reflected path after `τ` is `P A` times the integral of `G` of the
reflected path. -/
theorem reflected_strongMarkov_of_eq_zero (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P)
    (hℱ : StronglyAdapted ℱ fun t ω ↦ Y ω t)
    (hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ Y ω t - Y ω s) inferInstance) (ℱ s) P)
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {G : (ℝ≥0 → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (h0 : ∀ᵐ ω ∂P.restrict A, Cadlag.reflected (Y ω) (τ ω).untopA = 0) :
    ∫⁻ ω in A, G (fun t ↦ Cadlag.reflected (Y ω) ((τ ω).untopA + t)) ∂P =
      P A * ∫⁻ ω, G (Cadlag.reflected (Y ω)) ∂P := by
  -- Almost every path starts at `0`, so reflecting it from height `0` is reflecting it at its
  -- running infimum.
  have hrefl : ∫⁻ ω, G (Cadlag.reflectFrom 0 (Y ω)) ∂P = ∫⁻ ω, G (Cadlag.reflected (Y ω)) ∂P :=
    lintegral_congr_ae <| hY.ae_eval_zero.mono fun _ h ↦ by
      simp only [Cadlag.reflectFrom_zero_left h.le]
  calc ∫⁻ ω in A, G (fun t ↦ Cadlag.reflected (Y ω) ((τ ω).untopA + t)) ∂P
      = ∫⁻ ω in A, ∫⁻ ω', G (Cadlag.reflectFrom (Cadlag.reflected (Y ω) (τ ω).untopA) (Y ω'))
          ∂P ∂P := hY.reflected_strongMarkov hℱ hindep hτ hfin hG hA
    _ = ∫⁻ _ in A, ∫⁻ ω, G (Cadlag.reflected (Y ω)) ∂P ∂P :=
        lintegral_congr_ae <| h0.mono fun _ h ↦ by simp only [h, hrefl]
    _ = P A * ∫⁻ ω, G (Cadlag.reflected (Y ω)) ∂P := by rw [setLIntegral_const, mul_comm]

end TauCeti.IsLevyProcessInLaw
