/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.MarkovChain
import Mathlib.Analysis.Complex.Exponential

/-!
# Three steps of a two-state Markov chain are close to Poisson

A numerical instance of the Poisson approximation for a two-state Markov chain,
`TauCeti.Probability.tvDist_occurrences_le_of_twoStateChain`. The chain on `{false, true}` is `true`
at time `0` with probability `1/10`, moves from `false` to `true` with probability `1/10`, and stays
at `true` with probability `1/5`. The success probabilities of its first three states are `1/10`,
`11/100` and `111/1000`, so the mean number of successes is `λ = 321/1000`.

With the windows `{i - 1, i, i + 1}` the first and the last state are only separated by the middle
one. The terms of the theorem of Arratia, Goldstein and Gordon are `b₁ = 0.080841`, `b₂ = 0.084`
and `b₃ ≤ 9/2500`, and the law of the number of successes is within `0.29` of `Po(λ)`, in the total
variation distance with values in `[0, 2]`.

## Main statements

* `TauCeti.Probability.sum_integral_abs_condExp_sub_threeStates_le`: `b₃ ≤ 9/2500`.
* `TauCeti.Probability.tvDist_occurrences_threeStates_le`: the distance to the Poisson law is at
  most `0.29`.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ν : Measure Bool} [IsProbabilityMeasure ν] {a b : unitInterval}
  {ξ : Measure (Fin 3 → Bool)}

/-- The success probability at time `i + 1` in terms of the one at time `i`. -/
private theorem measureReal_eval_succ (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω (i + 1) = true} =
      a * (1 - (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true}) +
        (1 - b) * (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} := by
  set P := markovChainLaw ν (twoStateChain a b)
  have h (k : ℕ) : P.real {ω | ω k = true} = (P.map fun ω ↦ ω k).real {true} :=
    (map_measureReal_apply (measurable_pi_apply k) (measurableSet_singleton _)).symm
  have : IsProbabilityMeasure (P.map fun ω ↦ ω i) :=
    Measure.markovChainLaw_map_eval ν (twoStateChain a b) i ▸ inferInstance
  rw [h, h, markovChainLaw_map_eval_succ, twoStateChain_comp_real_true,
    measureReal_singleton_false, probReal_univ]

omit [IsProbabilityMeasure ν] in
/-- Two consecutive successes: the chain is at `true` at time `i` and stays there. -/
private theorem measureReal_eval_and_eval_succ (i : ℕ) :
    (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true ∧ ω (i + 1) = true} =
      (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} * (1 - b) := by
  set P := markovChainLaw ν (twoStateChain a b)
  have h1 : P {ω | ω i = true ∧ ω (i + 1) = true} =
      (P.map fun ω ↦ (ω i, ω (i + 1))) ({true} ×ˢ {true}) := by
    rw [Measure.map_apply (by fun_prop) .of_discrete]
    rfl
  have h2 : P {ω | ω i = true} = (P.map fun ω ↦ ω i) {true} := by
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)]
    rfl
  rw [measureReal_def, h1, markovChainLaw_map_pair_succ,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ENNReal.toReal_mul, ← h2, ← measureReal_def, ← measureReal_def, twoStateChain_true_real_true]

/-- The success probabilities of the three states. -/
private theorem measureReal_threeStates (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true} = 1 / 10 ∧ ξ.real {x | x 1 = true} = 11 / 100 ∧
      ξ.real {x | x 2 = true} = 111 / 1000 := by
  have h (i : Fin 3) : ξ.real {x | x i = true} =
      (markovChainLaw ν (twoStateChain a b)).real {ω | ω i = true} := by
    rw [hξ, map_measureReal_apply (by fun_prop) .of_discrete]
    rfl
  have h0 : (markovChainLaw ν (twoStateChain a b)).real {ω | ω 0 = true} = 1 / 10 := by
    rw [← hν, ← markovChainLaw_map_eval_zero ν (twoStateChain a b),
      map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      markovChainLaw_map_eval_zero]
    rfl
  have h1 := measureReal_eval_succ (ν := ν) (a := a) (b := b) 0
  have h2 := measureReal_eval_succ (ν := ν) (a := a) (b := b) 1
  rw [h0, ha, hb] at h1
  norm_num at h1
  rw [h1, ha, hb] at h2
  norm_num at h2
  exact ⟨(h 0).trans h0, (h 1).trans h1, (h 2).trans h2⟩

/-- The joint success probabilities of neighbouring states. -/
private theorem measureReal_threeStates_and (hν : ν.real {true} = 1 / 10) (ha : (a : ℝ) = 1 / 10)
    (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true ∧ x 1 = true} = 1 / 50 ∧
      ξ.real {x | x 1 = true ∧ x 2 = true} = 11 / 500 := by
  obtain ⟨h0, h1, -⟩ := measureReal_threeStates hν ha hb hξ
  rw [hξ, map_measureReal_apply (by fun_prop) .of_discrete] at h0 h1 ⊢
  rw [map_measureReal_apply (by fun_prop) .of_discrete]
  constructor
  · refine (measureReal_eval_and_eval_succ 0).trans ?_
    rw [show (markovChainLaw ν (twoStateChain a b)).real {ω | ω 0 = true} = 1 / 10 from h0, hb]
    norm_num
  · refine (measureReal_eval_and_eval_succ 1).trans ?_
    rw [show (markovChainLaw ν (twoStateChain a b)).real {ω | ω 1 = true} = 11 / 100 from h1, hb]
    norm_num

/-- For three states of the chain that starts at `true` with probability `1/10`, enters `true` with
probability `1/10` and leaves it with probability `4/5`, and for the windows `{i - 1, i, i + 1}`,
the term `b₃` of Arratia, Goldstein and Gordon is at most `9/2500`. -/
theorem sum_integral_abs_condExp_sub_threeStates_le (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i : Fin 3, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap (fun (x : Fin 3 → Bool)
        (j : {j // j ∉ Finset.univ.filter fun j : Fin 3 ↦
          (j : ℕ) ≤ (i : ℕ) + 1 ∧ (i : ℕ) ≤ (j : ℕ) + 1}) ↦ x j) inferInstance] x -
        ξ.real {x | x i = true}| ∂ξ ≤ 9 / 2500 := by
  refine (sum_integral_abs_condExp_sub_le_of_twoStateChain ν a b hξ 1).trans_eq ?_
  obtain ⟨h0, -, -⟩ := measureReal_threeStates hν ha hb hξ
  have hs : (Finset.univ.filter fun i : Fin 3 ↦ (i : ℕ) + 1 + 1 < 3) = {0} := by decide
  rw [hs, Finset.sum_singleton, h0, ha, hb]
  norm_num [abs_of_pos]

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the law of the number of visits to `true` in the first
three states is within `0.29` of the Poisson law with the same mean `λ = 0.321`. -/
theorem tvDist_occurrences_threeStates_le (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤ 29 / 100 := by
  refine (tvDist_occurrences_le_of_twoStateChain ν a b hξ 1).trans ?_
  obtain ⟨h0, h1, h2⟩ := measureReal_threeStates hν ha hb hξ
  obtain ⟨h01, h12⟩ := measureReal_threeStates_and hν ha hb hξ
  have h10 : ξ.real {x | x 1 = true ∧ x 0 = true} = 1 / 50 := by simpa only [and_comm] using h01
  have h21 : ξ.real {x | x 2 = true ∧ x 1 = true} = 11 / 500 := by simpa only [and_comm] using h12
  have hint : (intensity ξ : ℝ) = 321 / 1000 := by
    rw [coe_intensity, Fin.sum_univ_three, h0, h1, h2]
    norm_num
  have hs : (Finset.univ.filter fun i : Fin 3 ↦ (i : ℕ) + 1 + 1 < 3) = {0} := by decide
  have hN0 : (Finset.univ.filter fun j : Fin 3 ↦
      (j : ℕ) ≤ ((0 : Fin 3) : ℕ) + 1 ∧ ((0 : Fin 3) : ℕ) ≤ (j : ℕ) + 1) = {0, 1} := by decide
  have hN1 : (Finset.univ.filter fun j : Fin 3 ↦
      (j : ℕ) ≤ ((1 : Fin 3) : ℕ) + 1 ∧ ((1 : Fin 3) : ℕ) ≤ (j : ℕ) + 1) = {0, 1, 2} := by decide
  have hN2 : (Finset.univ.filter fun j : Fin 3 ↦
      (j : ℕ) ≤ ((2 : Fin 3) : ℕ) + 1 ∧ ((2 : Fin 3) : ℕ) ≤ (j : ℕ) + 1) = {1, 2} := by decide
  have hE0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have hE1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have hE2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  rw [hs, Fin.sum_univ_three, Fin.sum_univ_three, hN0, hN1, hN2, hE0, hE1, hE2, hint, ha, hb]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, h0, h1, h2, h01, h12, h10, h21]
  have hexp : 7249 / 10000 ≤ Real.exp (-(321 / 1000)) := by
    have h := Real.exp_bound (x := -(321 / 1000)) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
    linarith [(abs_le.1 h).1]
  have hmin := min_le_left 1 ((321 / 1000 : ℝ) ^ (-(1 / 2 : ℝ)))
  generalize min 1 ((321 / 1000 : ℝ) ^ (-(1 / 2 : ℝ))) = c at hmin ⊢
  norm_num [abs_of_pos]
  linarith

end TauCeti.Probability
