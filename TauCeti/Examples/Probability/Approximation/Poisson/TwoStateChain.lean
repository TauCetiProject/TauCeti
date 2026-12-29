/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Process.Markov.Chain

/-!
# Three steps of a two-state Markov chain and the Poisson law

Three indicators form a Markov chain: the first is `true` with probability `1/10`, and each later
one is `true` with probability `1/5` after `true` and `1/10` after `false`. The probability of every
event about the three indicators is an explicit sum over the eight paths, which serves to evaluate
the terms of a Poisson bound as well as the distance that it bounds.

The mean number of `true` indicators is `λ = 0.321`. The total variation distance of the law of
their number from `Po(λ)`, Mathlib's `MeasureTheory.tvDist` with values in `[0, 2]`, is
`31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`, which is `0.0164` to four decimal places. The sign of the
difference of the point masses is known at every point, and
`MeasureTheory.tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le` gives the closed form.

## Main statements

* `TauCeti.Examples.PoissonTwoStateChain.measureReal_threeStates`: the probability of an event about
  the three indicators.
* `TauCeti.Examples.PoissonTwoStateChain.tvDist_threeStates_eq`: the distance in closed form.
* `TauCeti.Examples.PoissonTwoStateChain.abs_tvDist_threeStates_sub_lt`: its decimal value.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability

namespace TauCeti.Examples.PoissonTwoStateChain

/-- `e^(-0.321)` to six decimal places. -/
private theorem abs_exp_neg_sub_lt : |Real.exp (-(321 / 1000)) - 0.725423| < 0.000001 := by
  have h := Real.exp_bound (x := -(321 / 1000)) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

variable {ν : Measure Bool} {a b : I}

/-- The probability of a path of three states is the product of the initial and the transition
probabilities. -/
private theorem measureReal_threeStates_singleton (x : Fin 3 → Bool) :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real {x} =
      ν.real {x 0} * ((twoStateChain a b (x 0)).real {x 1} *
        (twoStateChain a b (x 1)).real {x 2}) := by
  rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton ν (twoStateChain a b) 2 x]
  simp [Fin.prod_univ_two, measureReal_def]

variable [IsProbabilityMeasure ν]

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the probability of an event about the first three
states is the sum of the probabilities of the paths, among the eight possible ones, that lie in the
event. -/
theorem measureReal_threeStates (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) (S : Set (Fin 3 → Bool)) [DecidablePred (· ∈ S)] :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real S =
      (if ![false, false, false] ∈ S then 729 / 1000 else 0) +
      (if ![false, false, true] ∈ S then 81 / 1000 else 0) +
      (if ![false, true, false] ∈ S then 72 / 1000 else 0) +
      (if ![false, true, true] ∈ S then 18 / 1000 else 0) +
      (if ![true, false, false] ∈ S then 72 / 1000 else 0) +
      (if ![true, false, true] ∈ S then 8 / 1000 else 0) +
      (if ![true, true, false] ∈ S then 16 / 1000 else 0) +
      (if ![true, true, true] ∈ S then 4 / 1000 else 0) := by
  have hν' : ν.real {false} = 9 / 10 := by
    rw [measureReal_singleton_false, hν, probReal_univ]
    norm_num
  have hS : S = (({x | x ∈ S} : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by simp
  have hu : (Finset.univ : Finset (Fin 3 → Bool)) = {![false, false, false], ![false, false, true],
    ![false, true, false], ![false, true, true], ![true, false, false], ![true, false, true],
    ![true, true, false], ![true, true, true]} := by decide
  conv_lhs => rw [hS, ← sum_measureReal_singleton, Finset.sum_filter, hu]
  simp only [measureReal_threeStates_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hν, hν', ha, hb,
    twoStateChain_false_real_true, twoStateChain_false_real_false, twoStateChain_true_real_true,
    twoStateChain_true_real_false]
  norm_num [add_assoc]

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the mean number of visits to `true` in the first three
states is `321/1000`. -/
theorem intensity_threeStates (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    intensity ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) =
      321 / 1000 := by
  ext
  simp only [coe_intensity, measureReal_threeStates hν ha hb, Fin.sum_univ_three]
  norm_num

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the total variation distance of the law of the number
of visits to `true` in the first three states from the Poisson law with the same mean
`λ = 321/1000` is `31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`. -/
theorem tvDist_threeStates_eq (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    tvDist (((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).map occurrences)
      (poissonMeasure (321 / 1000)) =
      31 / 20 - 2 * Real.exp (-(321 / 1000)) *
        (1 + (321 / 1000) ^ 2 / 2 + (321 / 1000) ^ 3 / 6) := by
  have hP (k : ℕ) : (poissonMeasure (321 / 1000)).real {k} =
      Real.exp (-(321 / 1000)) * (321 / 1000) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  classical
  -- the law of the number of visits
  have hM (k : ℕ) : (((markovChainLaw ν (twoStateChain a b)).map
      fun ω (i : Fin 3) ↦ ω i).map occurrences).real {k} =
      (if 0 = k then 729 / 1000 else 0) + (if 1 = k then 225 / 1000 else 0) +
        (if 2 = k then 42 / 1000 else 0) + (if 3 = k then 4 / 1000 else 0) := by
    rw [map_measureReal_apply .of_discrete .of_discrete, measureReal_threeStates hν ha hb]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, occurrences_eq_sum_toNat,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd]
    split_ifs <;> norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_sub_lt
  -- the count has the larger mass exactly at `0`, `2` and `3`
  have hset : ({0, 2, 3} : Set ℕ) = (({0, 2, 3} : Finset ℕ) : Set ℕ) := by simp
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2, 3}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton]
  · simp only [hM, hP]
    norm_num [Nat.factorial]
    ring
  · rintro x (rfl | rfl | rfl) <;> rw [hM, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    match x, hx with
    | 0, hx | 2, hx | 3, hx => simp at hx
    | 1, _ =>
      rw [hM, hP]
      norm_num at hlo hhi ⊢
      linarith
    | x + 4, _ =>
      rw [hM, hP]
      simp only [show ¬ 0 = x + 4 by omega, show ¬ 1 = x + 4 by omega, show ¬ 2 = x + 4 by omega,
        show ¬ 3 = x + 4 by omega, ite_false, add_zero]
      positivity

/-- The distance `31/20 - 2 e^(-λ) (1 + λ²/2 + λ³/6)`, with `λ = 0.321`, is `0.0164`, to four
decimal places. -/
theorem abs_tvDist_threeStates_sub_lt (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5) :
    |tvDist (((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).map occurrences)
      (poissonMeasure (321 / 1000)) - 0.0164| < 0.00005 := by
  rw [tvDist_threeStates_eq hν ha hb]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_sub_lt
  rw [abs_lt]
  constructor <;> linarith

end TauCeti.Examples.PoissonTwoStateChain
