/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage

import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.LevyProcesses.FirstPassage

/-!
# Lévy processes with Cauchy marginals

If the law at time `1` of a Lévy process in law is the Cauchy law of location `x₀` and scale `γ`,
then its law at time `t` is the Cauchy law of location `t x₀` and scale `t γ`. For `x₀ = 0` and
`γ = 1` this is the Cauchy process. For `γ = 0` its value at each time `t` is almost surely `t x₀`,
since `cauchyMeasure x₀ 0` is the Dirac mass at `x₀`.

For `γ ≠ 0` the probability that the process is positive at time `t > 0` does not depend on `t` and
is not `0`. So a càdlàg version almost surely passes above its starting point `0` immediately, for
every location `x₀`. If random càdlàg paths converge to it in law for the J1 topology, their
first-passage times above every level converge in law to those of the process
(`TauCeti.IsLevyProcessInLaw.tendstoInDistribution_firstPassage`).

## Main results

In the namespace `TauCeti.IsLevyProcessInLaw`:

* `map_eval_eq_cauchyMeasure`: the law at time `t`.
* `ae_firstPassage_zero_eq_zero_of_map_eq_cauchyMeasure`: immediate passage above `0`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- If `X 1` has the Cauchy law of location `x₀` and scale `γ`, then `X t` has the Cauchy law of
location `t x₀` and scale `t γ`. At `t = 0` this is the Dirac mass at `0`. -/
theorem map_eval_eq_cauchyMeasure (hX : IsLevyProcessInLaw X P) {x₀ : ℝ} {γ : ℝ≥0}
    (h1 : P.map (X 1) = cauchyMeasure x₀ γ) (t : ℝ≥0) :
    P.map (X t) = cauchyMeasure (t * x₀) (t * γ) := by
  have := hX.isProbabilityMeasure
  have hlog : distLog (charFun (cauchyMeasure x₀ γ)) =
      fun u : ℝ ↦ (u : ℂ) * x₀ * Complex.I - ((γ : ℝ) : ℂ) * |u| := by
    rw [funext (charFun_cauchyMeasure x₀ γ)]
    exact distLog_cexp (by fun_prop) (by simp)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [hX.charFun_map_eq_cexp_mul_distLog, h1, hlog, charFun_cauchyMeasure]
  push_cast
  ring_nf

/-- A Lévy process whose value at time `1` has a Cauchy law of nonzero scale almost surely passes
above its starting point `0` immediately, even if the location `x₀` is negative. -/
theorem ae_firstPassage_zero_eq_zero_of_map_eq_cauchyMeasure {Y : Ω → Cadlag ℝ}
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {x₀ : ℝ} {γ : ℝ≥0} (hγ : γ ≠ 0)
    (h1 : P.map (fun ω ↦ Y ω 1) = cauchyMeasure x₀ γ) :
    ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0 := by
  -- The probability of `0 < Y t` is a positive constant `p`.
  let p := ENNReal.ofReal (1 / 2 - Real.arctan (-x₀ / γ) / Real.pi)
  have hp : p ≠ 0 := by
    have := Real.arctan_lt_pi_div_two (-x₀ / γ)
    rw [ENNReal.ofReal_ne_zero_iff, sub_pos, div_lt_iff₀ Real.pi_pos]
    linarith
  have hpos (t : ℝ≥0) (ht : 0 < t) : P {ω | 0 < Y ω t} = p := by
    calc P {ω | 0 < Y ω t} = cauchyMeasure (t * x₀) (t * γ) (Set.Ioi 0) :=
          HasLaw.measure_eq ⟨hY.aemeasurable t, hY.map_eval_eq_cauchyMeasure h1 t⟩
            (p := (· ∈ Set.Ioi 0)) measurableSet_Ioi
      _ = p := by
          rw [cauchyMeasure_Ioi _ (mul_ne_zero ht.ne' hγ), zero_sub, NNReal.coe_mul, ← mul_neg,
            mul_div_mul_left _ _ (NNReal.coe_ne_zero.2 ht.ne')]
  refine hY.hasIndepIncrements.ae_firstPassage_zero_eq_zero_of_not_tendsto
    (Cadlag.measurable_iff_eval.2 hY.measurable).aemeasurable hY.ae_eval_zero fun h ↦ hp ?_
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' <|
    eventually_mem_nhdsWithin.mono fun t ht ↦ (hpos t ht).symm) h

end TauCeti.IsLevyProcessInLaw
