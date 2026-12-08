/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Absorbing
public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Examples: long-run occupation frequencies

Worked values of the occupation limit
`MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`. For a Markov kernel on a
countable state space with measurable singletons, from any initial law, for almost every
realization the fraction `V_y(n) / n` of the times `1, …, n` spent at a state `y` tends to
`r_y = (m_y⁻¹).toReal` if the chain enters `y`, and to `0` if it does not, where `m_y` is the mean
return time to `y`.

* The switching chain on `Fin 2`, that is `TauCeti.Probability.cycleKernel 2`, has period `2` and
  mean return time `2`. Started at `0`, the fraction of time spent at `0` tends to `1/2` almost
  surely, and so does its mean, the Cesàro average of the return probabilities `p_n(0, 0)`. These
  return probabilities alternate between `1` and `0` and have no limit, so the occupation limit is
  not a limit of transition probabilities.
* In the absorbing two-state chain `TauCeti.Probability.absorbingChain p`, the state `true` is
  absorbing and `false` stays put with probability `p`. Started at `true`, the chain enters `false`
  with probability zero, so the fraction of time at `false` tends to `0` through the indicator of
  entrance. This holds even for `p = 1`, where `r_false = 1`. Started at `false` with `p ≠ 1`, the
  chain enters `false` at time zero but the mean return time is infinite, so the limit is again
  `0`, now because `r_false = 0`. For `p = 1`, started at `false`, the chain never moves and the
  fraction tends to `1` almost surely.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.10.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.Occupation

/-! ### The switching chain -/

-- The switching chain has period `2`, and its mean return time to `0` is `2`.
example : (cycleKernel 2).period 0 = 2 ∧ (cycleKernel 2).meanReturnTime 0 = 2 := by
  simp

-- The return probability `p_n(0, 0)` is `1` at even times and `0` at odd times.
example (n : ℕ) : (cycleKernel 2 ^ n) 0 {0} = if Even n then 1 else 0 := by
  simp only [cycleKernel_pow_apply_singleton_self, even_iff_two_dvd]

-- So `p_n(0, 0)` has no limit.
example : ¬ ∃ l, Tendsto (fun n => (cycleKernel 2 ^ n) 0 {0}) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hmul : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have heven : Tendsto (fun n : ℕ => (cycleKernel 2 ^ (2 * n)) 0 {0}) atTop (𝓝 l) :=
    hl.comp hmul
  have hodd : Tendsto (fun n : ℕ => (cycleKernel 2 ^ (2 * n + 1)) 0 {0}) atTop (𝓝 l) :=
    hl.comp ((tendsto_add_atTop_nat 1).comp hmul)
  have h1 (n : ℕ) : ¬ 2 ∣ 2 * n + 1 := by omega
  simp only [cycleKernel_pow_apply_singleton_self, dvd_mul_right, h1, ↓reduceIte,
    tendsto_const_nhds_iff] at heven hodd
  exact one_ne_zero (heven.trans hodd.symm)

-- Started at `0`, the fraction of the times `1, …, n` spent at `0` tends to `1/2` almost surely.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (cycleKernel 2),
    Tendsto (fun n : ℕ => (visitCount (fun k => ω (k + 1)) 0 n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  simpa using ae_tendsto_visitCount_div_cycleKernel 2 (Measure.dirac 0) 0

-- The mean of that fraction is the Cesàro average of `p_1(0, 0), …, p_n(0, 0)`, which also tends
-- to `1/2`.
example : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ((cycleKernel 2 ^ (i + 1)) 0).real {0}) / n)
    atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_visitCount_div_cycleKernel 2 (Measure.dirac 0) 0
  simp only [integral_div, Kernel.integral_visitCount_succ_markovChainLaw_dirac] at h
  simpa using h

/-! ### The absorbing two-state chain -/

section Absorbing

variable (p : unitInterval)

-- Started at `true`, the chain enters `false` with probability zero.
example : markovChainLaw (Measure.dirac true) (absorbingChain p)
    {ω | hittingAfter (fun n ω => ω n) {false} 0 ω ≠ ⊤} = 0 := by
  simp [hittingAfter_eq_top_iff]

-- So the indicator of entrance vanishes, and for almost every realization the fraction of time
-- spent at `false` tends to `0`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (absorbingChain p),
    Tendsto (fun n : ℕ => (visitCount (fun k => ω (k + 1)) false n : ℝ) / n) atTop (𝓝 0) := by
  have hnot : ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (absorbingChain p),
      hittingAfter (fun n ω => ω n) {false} 0 ω = ⊤ := by
    simp [ae_dirac_eq, hittingAfter_eq_top_iff]
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw (Measure.dirac true)
    (absorbingChain p) false, hnot] with ω hω hnotω
  simpa [hnotω] using hω

-- This includes `p = 1`, where `false` is positive recurrent with `r_false = 1`.
example : (absorbingChain 1).meanReturnTime false = 1 := by
  simp

-- Started at `false`, the chain enters `false` at time zero.
example : markovChainLaw (Measure.dirac false) (absorbingChain p)
    {ω | hittingAfter (fun n ω => ω n) {false} 0 ω ≠ ⊤} = 1 :=
  Kernel.markovChainLaw_dirac_setOf_hittingAfter_zero_ne_top _ false

section NotOne

variable {p} (hp : p ≠ 1)

include hp

-- For `p ≠ 1` the mean return time to `false` is infinite.
example : (absorbingChain p).meanReturnTime false = ∞ := by
  simp [hp]

-- So, started at `false`, for almost every realization the fraction of time spent at `false`
-- again tends to `0`, now because `r_false = 0`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (absorbingChain p),
    Tendsto (fun n : ℕ => (visitCount (fun k => ω (k + 1)) false n : ℝ) / n) atTop (𝓝 0) := by
  simpa [hp] using (absorbingChain p).ae_tendsto_visitCount_div_markovChainLaw_dirac false

-- The same holds from every initial law.
example (ν : Measure Bool) : ∀ᵐ ω ∂markovChainLaw ν (absorbingChain p),
    Tendsto (fun n : ℕ => (visitCount (fun k => ω (k + 1)) false n : ℝ) / n) atTop (𝓝 0) := by
  simpa [hp] using Measure.ae_tendsto_visitCount_div_markovChainLaw ν (absorbingChain p) false

-- From every finite initial law, the mean fraction of time spent at `false` tends to `0`.
example (ν : Measure Bool) [IsFiniteMeasure ν] :
    Tendsto (fun n : ℕ => ∫ ω, (visitCount (fun k => ω (k + 1)) false n : ℝ) / n
      ∂markovChainLaw ν (absorbingChain p)) atTop (𝓝 0) := by
  simpa [hp] using Measure.tendsto_integral_visitCount_div_markovChainLaw ν (absorbingChain p) false

end NotOne

-- For `p = 1` the chain never moves: started at `false`, for almost every realization the fraction
-- of time spent at `false` tends to `1`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (absorbingChain 1),
    Tendsto (fun n : ℕ => (visitCount (fun k => ω (k + 1)) false n : ℝ) / n) atTop (𝓝 1) := by
  simpa using (absorbingChain 1).ae_tendsto_visitCount_div_markovChainLaw_dirac false

end Absorbing

end TauCeti.Examples.Occupation
