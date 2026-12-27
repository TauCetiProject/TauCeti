/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.MeasureTheory.Integral.Bool
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# The path law of a two-state chain

Let `x₀, x₁, …` be the chain on `{false, true}` that moves from `false` to `true` with probability
`a` and back with probability `b`, and let `pᵢ` be the probability that `xᵢ` is `true`. This file
computes `pᵢ` and the probability of visits to `true` at two given times, and shows that the centred
indicators `xᵢ - pᵢ` are contracted by conditioning on the past: given the history up to time `j`,
the mean of `xⱼ₊ᵣ - pⱼ₊ᵣ` is `(1 - a - b) ^ r * (xⱼ - pⱼ)`.

## Main statements

* `MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_true`: the value of `pᵢ`.
* `MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_and_eval_add`: the probability of
  visits to `true` at times `i` and `i + k` is `pᵢ` times the probability of `true` after `k` steps
  from `true`.
* `MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_and_eval_succ`: the case `k = 1`,
  where the second factor is `1 - b`.
* `MeasureTheory.Measure.condExp_eval_sub_markovChainLaw_twoStateChain`: the conditional mean of a
  centred indicator given the history.
* `MeasureTheory.Measure.integral_abs_eval_sub_markovChainLaw_twoStateChain`,
  `MeasureTheory.Measure.integral_abs_condExp_eval_sub_markovChainLaw_twoStateChain`: the mean
  absolute values of a centred indicator and of its conditional mean.

## References

* David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer, *Markov Chains and
  Mixing Times*, second edition, American Mathematical Society, 2017, §1.1 for the chain.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable (ν : Measure Bool) (a b : unitInterval)

/-- The success probability at time `i`, read off the time-`i` law. -/
private theorem measureReal_eval_eq_true (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} =
      ((twoStateChain a b ^ i) ∘ₘ ν).real {true} := by
  rw [measureReal_def, Measure.markovChainLaw_setOf_apply_eq_comp, measureReal_def]

/-- Two successes at distance `k`: the chain is at `true` at time `i` and again `k` steps later. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_and_eval_add
    (i k : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true ∧ ω (i + k) = true} =
      (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} *
        (a / (a + b) + (1 - a - b) ^ k * (1 - a / (a + b))) := by
  have hB : MeasurableSet[Filtration.piLE i] {ω : ℕ → Bool | ω i = true} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using
      Filtration.adapted_piLE (X := fun _ : ℕ ↦ Bool) i (measurableSet_singleton true)
  have h := Measure.markovChainLaw_inter_preimage_eval_add_of_const ν (twoStateChain a b)
    (k := k) (a := true) hB (fun _ hω ↦ hω) (measurableSet_singleton true)
  rw [← twoStateChain_pow_true_real_true a b k, measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, ← h]
  simp only [Set.ofPred_and, Set.preimage, Set.mem_singleton_iff]

/-- Two consecutive successes: the chain is at `true` at time `i` and stays there. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_and_eval_succ (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true ∧ ω (i + 1) = true} =
      (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} * (1 - b) := by
  rw [Measure.markovChainLaw_twoStateChain_real_eval_and_eval_add,
    ← twoStateChain_pow_true_real_true, pow_one, twoStateChain_true_real_true]

variable [IsProbabilityMeasure ν]

/-- The success probability at time `i`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_real_eval_true (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} =
      a / (a + b) + (1 - a - b) ^ i * (ν.real {true} - a / (a + b)) := by
  rw [measureReal_eval_eq_true, twoStateChain_pow_comp_real_true]

/-- The mean absolute deviation of the `i`-th indicator of the chain. -/
theorem _root_.MeasureTheory.Measure.integral_abs_eval_sub_markovChainLaw_twoStateChain (i : ℕ) :
    ∫ ω, |((ω i).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true}|
        ∂markovChainLaw ν (twoStateChain a b) =
      2 * ((markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} *
        (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true})) :=
  (measurable_pi_apply i).aemeasurable.integral_abs_toNat_sub_measureReal

/-- Given the history up to time `j`, the centred indicator at time `j + r` has conditional mean
`(1 - a - b) ^ r` times the centred indicator at time `j`. -/
theorem _root_.MeasureTheory.Measure.condExp_eval_sub_markovChainLaw_twoStateChain (j r : ℕ) :
    (markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω (j + r)).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω (j + r) = true} | Filtration.piLE j]
      =ᵐ[markovChainLaw ν (twoStateChain a b)] fun ω ↦ (1 - (a : ℝ) - b) ^ r *
        (((ω j).toNat : ℝ) - (markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true}) := by
  set c := (markovChainLaw ν (twoStateChain a b)).real {ω | ω (j + r) = true} with hc
  have hsh := Measure.condExp_shift_iterate_markovChainLaw ν (twoStateChain a b) j
    (f := fun y ↦ ((y r).toNat : ℝ) - c)
    ((measurable_pi_apply r).aemeasurable.integrable_toNat_sub c)
  simp only [shift_iterate_apply, Nat.add_comm r j] at hsh
  refine hsh.trans (.of_forall fun ω ↦ ?_)
  -- compare the chain started at `ω j` with the chain started from the time-`j` law
  have h := twoStateChain_pow_comp_real_true_sub a b r (ν := Measure.dirac (ω j))
    (ν' := (twoStateChain a b ^ j : Kernel Bool Bool) ∘ₘ ν) (measure_univ.trans measure_univ.symm)
  rw [Measure.comp_assoc, ← Kernel.pow_add, Nat.add_comm r j, ← measureReal_eval_eq_true,
    ← measureReal_eval_eq_true, ← measureReal_eval_eq_true, ← hc] at h
  have hdirac : (Measure.dirac (ω j)).real {true} = ((ω j).toNat : ℝ) := by
    cases ω j <;> simp
  beta_reduce
  rw [integral_sub (by simpa using (measurable_pi_apply r).aemeasurable.integrable_toNat_sub 0)
    (integrable_const _), integral_const, probReal_univ, one_smul, integral_toNat_apply, h, hdirac]

/-- The mean absolute value of the conditional mean in
`MeasureTheory.Measure.condExp_eval_sub_markovChainLaw_twoStateChain`. -/
theorem _root_.MeasureTheory.Measure.integral_abs_condExp_eval_sub_markovChainLaw_twoStateChain
    (j r : ℕ) :
    ∫ ω, |(markovChainLaw ν (twoStateChain a b))[fun ω ↦ ((ω (j + r)).toNat : ℝ) -
        (markovChainLaw ν (twoStateChain a b)).real {ω | ω (j + r) = true} | Filtration.piLE j] ω|
          ∂markovChainLaw ν (twoStateChain a b) =
      2 * |1 - (a : ℝ) - b| ^ r * ((markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true} *
        (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω j = true})) := by
  rw [integral_congr_ae ((Measure.condExp_eval_sub_markovChainLaw_twoStateChain ν a b j r).mono
    fun ω h ↦ congrArg abs h)]
  simp only [abs_mul, abs_pow]
  rw [integral_const_mul, Measure.integral_abs_eval_sub_markovChainLaw_twoStateChain]
  ring

end TauCeti.Probability
