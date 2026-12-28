/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic

import TauCeti.Data.Real.Supremum
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.LevyProcesses.Reversal
import TauCeti.Probability.Process.SkorokhodSpace.Continuous

/-!
# The drawdown of Brownian motion at a fixed time

The drawdown of a real Brownian motion `B` at time `t` is the distance `sup_{[0,t]} B - B t` from
the running maximum down to the current value. It vanishes exactly when `t` is a record time, that
is, when `B s ≤ B t` for every `s ≤ t`. This file proves that the drawdown at a fixed time `t` has
the law of `|B t|`, like the running maximum itself
(`ProbabilityTheory.IsBrownianReal.hasLaw_iSup_Iic_map_abs`). This is the one-time marginal of
Lévy's theorem that the process `sup_{[0,t]} B - B t` has the law of `|B t|` as a process.

A Brownian motion is a Lévy process, so reversing its path at time `t` shows that the drawdown at
time `t` has the law of `-inf_{[0,t]} B`
(`TauCeti.IsLevyProcessInLaw.identDistrib_runningSup_sub_eval`), and the reflection principle gives
the law of the running minimum.

## Main results

* `ProbabilityTheory.IsBrownianReal.hasLaw_iSup_Iic_sub_eval_map_abs`: for every `t`, the drawdown
  `sup_{[0,t]} B - B t` has the law of `|B t|`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 6.9.5 (p. 182), for Lévy's theorem.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Proposition VI.3.
-/

public section

open MeasureTheory Set TauCeti
open scoped NNReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The drawdown of Brownian motion at a fixed time.** For every time `t ≥ 0`, the distance
`(⨆ s : Set.Iic t, B s ω) - B t ω` from the running maximum down to the current value of a real
Brownian motion has the law of `|B t|`, namely `(gaussianReal 0 t).map (|·|)`. -/
theorem hasLaw_iSup_Iic_sub_eval_map_abs (hB : IsBrownianReal B P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ (⨆ s : Iic t, B s ω) - B t ω) ((gaussianReal 0 t).map (|·|)) P := by
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  let X (ω : Ω) : Cadlag ℝ := Cadlag.ofContinuous ⟨(W · ω), hWc ω⟩
  have hXW (ω : Ω) : ⇑(X ω) = (W · ω) := Cadlag.coe_ofContinuous _
  have hX : IsLevyProcessInLaw (fun t ω ↦ X ω t) P := by
    simpa only [hXW] using
      IsLevyProcessInLaw.of_isPreBrownianReal hW.toIsPreBrownianReal fun t ↦ (hWm t).measurable
  -- The running minimum of `W` is that of the Brownian motion `-W`, up to sign.
  have hinf : HasLaw (fun ω ↦ -(X ω).pathInf 0 t) ((gaussianReal 0 t).map (|·|)) P := by
    refine (hW.neg.hasLaw_iSup_Iic_map_abs t).congr (.of_forall fun ω ↦ ?_)
    beta_reduce
    rw [Cadlag.pathInf_def, hXW, ← bot_eq_zero, Icc_bot, sInf_image', neg_eq_iff_eq_neg,
      ← Real.iInf_neg]
    simp
  refine ((hX.identDistrib_runningSup_sub_eval t).symm.hasLaw hinf).congr (hWB.mono fun ω hω ↦ ?_)
  simp [Cadlag.runningSup_apply, sSup_image', hXW, hω]

end ProbabilityTheory.IsBrownianReal
