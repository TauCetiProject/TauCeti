/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.VarianceGrowth
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance

/-!
# Examples: the growth of the variance of sums along a finite Markov chain

* The chain of period two on four states of
  `TauCeti.Examples.AsymptoticVariance.periodicChain` is irreducible, so the limit theorem
  `ProbabilityTheory.Kernel.Invariant.tendsto_variance_sum_div` applies to it from every initial
  law: for `f = (1, -2, 1/2, 3)`, `Var(S_n) / n → 7552899/5180116`.
* Irreducibility is not needed as long as `1 - P + Π` is invertible. The two-state chain that moves
  from `false` to `true` with probability `a ≠ 0` and then stays there has a transient state, and
  `Var(S_n) / n → 0` from every initial law.
* The invertibility of `1 - P + Π` cannot be dropped. For the chain that never moves,
  `S_n = n f (X 0)`, so that `Var(S_n) = n ^ 2 Var_ν f` grows quadratically.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped Topology

namespace TauCeti.Examples.AsymptoticVariance

/-- From every initial law, the variance of the sums of `f = (1, -2, 1/2, 3)` along the chain of
period two, divided by the number of terms, tends to `7552899/5180116`. -/
theorem tendsto_variance_sum_div_periodicChain (ν : Measure (Fin 4)) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ Var[fun ω : ℕ → Fin 4 ↦
        ∑ k ∈ Finset.range n, ![1, -2, 1 / 2, 3] (ω k); markovChainLaw ν periodicChain] / n)
      atTop (𝓝 (7552899 / 5180116 : ℝ)) :=
  periodicChain_asymptoticVariance.1 ▸ periodicChain_invariant.tendsto_variance_sum_div ν _

/-- For the two-state chain that moves from `false` to `true` with probability `a ≠ 0` and is then
absorbed, the variance of the sums divided by the number of terms tends to `0`. -/
theorem tendsto_variance_sum_div_absorbing {a : unitInterval} (ha : a ≠ 0) (ν : Measure Bool)
    [IsProbabilityMeasure ν] (f : Bool → ℝ) :
    Tendsto (fun n : ℕ ↦ Var[fun ω : ℕ → Bool ↦ ∑ k ∈ Finset.range n, f (ω k);
        markovChainLaw ν (twoStateChain a 0)] / n) atTop (𝓝 0) := by
  have hA := (isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff a 0
    (π := twoStateEquilibrium a 0)).2 (by simpa using ha)
  simpa using (twoStateChain_invariant_twoStateEquilibrium a 0).tendsto_variance_sum_div_of_isUnit
    hA ν f

/-- For the chain that never moves, the variance of the sums grows quadratically. -/
theorem variance_sum_id {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) (f : S → ℝ) (n : ℕ) :
    Var[fun ω : ℕ → S ↦ ∑ k ∈ Finset.range n, f (ω k); markovChainLaw ν Kernel.id] =
      n ^ 2 * Var[f; ν] := by
  have hconst : Measurable fun (x : S) (_ : ℕ) ↦ x := measurable_of_finite _
  have hlaw : markovChainLaw ν Kernel.id = ν.map fun x _ ↦ x := by
    have hid : (Kernel.id : Kernel S S) = Kernel.deterministic id measurable_id :=
      Kernel.ext fun x ↦ by rw [Kernel.id_apply, Kernel.deterministic_apply, id]
    simp only [hid, Measure.markovChainLaw_deterministic, Function.iterate_id, id]
  have hsum : Measurable fun ω : ℕ → S ↦ ∑ k ∈ Finset.range n, f (ω k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_of_finite f).comp (measurable_pi_apply k)
  rw [hlaw, variance_map hsum.aemeasurable hconst.aemeasurable]
  simp only [Function.comp_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact variance_const_mul _ _ _

end TauCeti.Examples.AsymptoticVariance
