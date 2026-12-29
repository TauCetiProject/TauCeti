/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.Examples.Probability.Approximation.Poisson.TwoStateChain
import TauCeti.Probability.Approximation.Poisson.LocalDependence
import TauCeti.Probability.Approximation.Poisson.NeighbourhoodDependence
import TauCeti.Probability.MarkovChain.Examples.TwoState.PathLaw

/-!
# The terms `b₁`, `b₂` and `b₃` for three states of a Markov chain

The theorem of Arratia, Goldstein and Gordon bounds the distance between the law of a number of
indicators and the Poisson law with the same mean `λ` by
`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, 1.4 λ^(-1/2)) · b₃)`. The size bound `min(1, λ^(-1/2))` on
the Stein solution in Ross, Lemma 4.4 (`TauCeti.Probability.abs_poissonSteinSolution_le`), sharpens
the factor of `b₃`, and this file uses the sharpened bound
`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · b₃)`. The term `b₃` measures how far each
indicator is from being independent of the indicators outside its neighbourhood. This file computes
the three terms for a family in which `b₃` is small but not zero.

The indicators are the first three states of the chain on `{false, true}` that enters `true` with
probability `a` and leaves it with probability `b`, and the neighbourhood of a time consists of the
times at distance at most `1`. Only the first and the last state are outside each other's
neighbourhood, and their covariance is `p (1 - p) (1 - a - b)²`, where `p` is the probability of
starting at `true`. Each of them contributes twice this number to `b₃`, so
`b₃ = 4 p (1 - p) (1 - a - b)²`.

For `p = 1/10`, `a = 1/10` and `b = 4/5` this gives `λ = 0.321`, `b₁ = 0.080841`, `b₂ = 0.084`,
`b₃ = 0.0036` and the bound `0.289`. The distance itself is `0.0164`, by
`TauCeti.Examples.PoissonTwoStateChain.abs_tvDist_threeStates_sub_lt`.

## Main statements

* `TauCeti.Examples.ThreeStates.sum_integral_abs_condExp_sub_eq`: the value of `b₃` for every chain.
* `TauCeti.Examples.ThreeStates.sum_integral_abs_condExp_sub_eq_nine_div`: its value `9/2500` for
  the chain above.
* `TauCeti.Examples.ThreeStates.abs_bound_sub_lt`: the bound for this chain is `0.289`, to three
  decimal places.
* `TauCeti.Examples.ThreeStates.tvDist_occurrences_le`: the resulting bound `0.29` for the distance
  to the Poisson law.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293, Lemma 4.4,
  for the factor `min(1, λ^(-1/2))`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.ThreeStates

/-- The times `0, 1, 2` at distance at most `1` from the time `i`. -/
def window (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter fun j ↦ (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1

/-- The defining equation of `window`. -/
theorem window_def (i : Fin 3) :
    window i = Finset.univ.filter fun j : Fin 3 ↦ (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1 :=
  (rfl)

/-- Membership in the window of a time. -/
@[simp]
theorem mem_window {i j : Fin 3} : j ∈ window i ↔ (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1 := by
  simp [window]

private theorem window_zero : window 0 = {0, 1} := by decide

private theorem window_one : window 1 = {0, 1, 2} := by decide

private theorem window_two : window 2 = {1, 2} := by decide

variable {ν : Measure Bool} [IsProbabilityMeasure ν] {a b : unitInterval}
  {ξ : Measure (Fin 3 → Bool)}

/-- The mass `a / (a + b)` of the invariant law at `true`, times `a + b`, is `a`, also for
`a = b = 0`. -/
private theorem div_add_mul_add (a b : unitInterval) : (a : ℝ) / (a + b) * (a + b) = a :=
  div_mul_cancel_of_imp fun h ↦ by linarith [unitInterval.nonneg a, unitInterval.nonneg b]

/-- The law of the three states is a probability measure. -/
private theorem isProbabilityMeasure_of_eq_map
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    IsProbabilityMeasure ξ :=
  hξ ▸ (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable (by fun_prop))).2 inferInstance

/-- The success probabilities of the three states, in terms of that of the first. -/
private theorem measureReal_apply
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true} = ν.real {true} ∧
      ξ.real {x | x 1 = true} = a + (1 - a - b) * ν.real {true} ∧
      ξ.real {x | x 2 = true} =
        a + (1 - a - b) * (a + (1 - a - b) * ν.real {true}) := by
  have hlaw : HasLaw (fun ω (i : Fin 3) ↦ ω i) ξ (markovChainLaw ν (twoStateChain a b)) :=
    ⟨Measurable.aemeasurable (by fun_prop), hξ.symm⟩
  have h (i : Fin 3) := hlaw.measureReal_eq (p := fun x ↦ x i = true) .of_discrete
  rw [← h, ← h, ← h, Measure.markovChainLaw_twoStateChain_real_eval_true,
    Measure.markovChainLaw_twoStateChain_real_eval_true,
    Measure.markovChainLaw_twoStateChain_real_eval_true]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  exact ⟨by ring, by linear_combination div_add_mul_add a b,
    by linear_combination (2 - (a : ℝ) - b) * div_add_mul_add a b⟩

omit [IsProbabilityMeasure ν] in
/-- The joint success probabilities of two of the three states, in terms of the success
probabilities. -/
private theorem measureReal_apply_and
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true ∧ x 1 = true} = ξ.real {x | x 0 = true} * (1 - b) ∧
      ξ.real {x | x 1 = true ∧ x 2 = true} = ξ.real {x | x 1 = true} * (1 - b) ∧
      ξ.real {x | x 0 = true ∧ x 2 = true} = ξ.real {x | x 0 = true} *
        (a / (a + b) + (1 - a - b) ^ 2 * (1 - a / (a + b))) := by
  have hlaw : HasLaw (fun ω (i : Fin 3) ↦ ω i) ξ (markovChainLaw ν (twoStateChain a b)) :=
    ⟨Measurable.aemeasurable (by fun_prop), hξ.symm⟩
  have h (i : Fin 3) := hlaw.measureReal_eq (p := fun x ↦ x i = true) .of_discrete
  have h' (i j : Fin 3) :=
    hlaw.measureReal_eq (p := fun x ↦ x i = true ∧ x j = true) .of_discrete
  rw [← h, ← h, ← h', ← h', ← h']
  exact ⟨Measure.markovChainLaw_twoStateChain_real_eval_and_eval_succ ν a b 0,
    Measure.markovChainLaw_twoStateChain_real_eval_and_eval_succ ν a b 1,
    Measure.markovChainLaw_twoStateChain_real_eval_and_eval_add ν a b 0 2⟩

/-- **The term `b₃` for three states of a chain.** If the chain starts at `true` with probability
`p`, enters `true` with probability `a` and leaves it with probability `b`, then `b₃` for the
windows of radius `1` is `4 p (1 - p) (1 - a - b)²`. -/
theorem sum_integral_abs_condExp_sub_eq
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap
        (fun (x : Fin 3 → Bool) (j : {j // j ∉ window i}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ =
      4 * (ν.real {true} * (1 - ν.real {true})) * (1 - a - b) ^ 2 := by
  have := isProbabilityMeasure_of_eq_map hξ
  obtain ⟨h0, -, h2⟩ := measureReal_apply hξ
  have hcov : ξ.real {x | x 0 = true ∧ x 2 = true} -
      ξ.real {x | x 0 = true} * ξ.real {x | x 2 = true} =
        ν.real {true} * (1 - ν.real {true}) * (1 - a - b) ^ 2 := by
    rw [(measureReal_apply_and hξ).2.2, h0, h2]
    linear_combination ν.real {true} * (2 - (a : ℝ) - b) * div_add_mul_add a b
  have hnonneg : 0 ≤ ν.real {true} * (1 - ν.real {true}) * (1 - (a : ℝ) - b) ^ 2 :=
    mul_nonneg (mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)) (sq_nonneg _)
  -- The middle state has no state outside its window.
  have hone : ∫ x, |ξ[fun x ↦ ((x 1).toNat : ℝ) | MeasurableSpace.comap
      (fun (x : Fin 3 → Bool) (j : {j // j ∉ window 1}) ↦ x j) inferInstance] x -
        ξ.real {x | x 1 = true}| ∂ξ = 0 := by
    have : IsEmpty {j // j ∉ window 1} :=
      ⟨fun j ↦ j.property ((by decide : ∀ k, k ∈ window 1) j)⟩
    rw [integral_abs_condExp_sub_eq_sum]
    simp
  rw [Fin.sum_univ_three, hone,
    integral_abs_condExp_sub_eq_of_compl_eq_singleton ξ 0 (j := 2) (by decide),
    integral_abs_condExp_sub_eq_of_compl_eq_singleton ξ 2 (j := 0) (by decide)]
  simp only [and_comm (a := _ = true) (b := _ = true), mul_comm (ξ.real {x | x 2 = true})] at hcov ⊢
  rw [hcov, abs_of_nonneg hnonneg]
  ring

/-- For the chain that starts at `true` with probability `1/10`, enters `true` with probability
`1/10` and leaves it with probability `4/5`, the term `b₃` is `9/2500`. -/
theorem sum_integral_abs_condExp_sub_eq_nine_div (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap
        (fun (x : Fin 3 → Bool) (j : {j // j ∉ window i}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ = 9 / 2500 := by
  rw [sum_integral_abs_condExp_sub_eq hξ, hν, ha, hb]
  norm_num

/-- For the same chain, `b₁ = 0.080841`. -/
theorem sum_measureReal_mul_eq (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i, ∑ j ∈ window i, ξ.real {x | x i = true} * ξ.real {x | x j = true} = 0.080841 := by
  obtain ⟨h0, h1, h2⟩ := measureReal_apply hξ
  rw [Fin.sum_univ_three, window_zero, window_one, window_two]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, h0, h1, h2, hν, ha, hb]
  norm_num

/-- For the same chain, `b₂ = 0.084`. -/
theorem sum_measureReal_and_eq (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i, ∑ j ∈ (window i).erase i, ξ.real {x | x i = true ∧ x j = true} = 0.084 := by
  obtain ⟨h0, h1, -⟩ := measureReal_apply hξ
  obtain ⟨h01, h12, -⟩ := measureReal_apply_and hξ
  have h10 : ξ.real {x | x 1 = true ∧ x 0 = true} = ξ.real {x | x 0 = true} * (1 - b) := by
    simpa only [and_comm] using h01
  have h21 : ξ.real {x | x 2 = true ∧ x 1 = true} = ξ.real {x | x 1 = true} * (1 - b) := by
    simpa only [and_comm] using h12
  have hE0 : (window 0).erase 0 = {1} := by decide
  have hE1 : (window 1).erase 1 = {0, 2} := by decide
  have hE2 : (window 2).erase 2 = {1} := by decide
  rw [Fin.sum_univ_three, hE0, hE1, hE2]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
    Fin.reduceEq, not_false_eq_true, h01, h10, h12, h21, h0, h1, hν, ha, hb]
  norm_num

/-- For the same chain, the bound of Arratia, Goldstein and Gordon with the factor of `b₃` sharpened
by Ross, Lemma 4.4, `2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · b₃)`, is `0.289`, to three
decimal places. -/
theorem abs_bound_sub_lt (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    |2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ *
          (∑ i, ∑ j ∈ window i, ξ.real {x | x i = true} * ξ.real {x | x j = true} +
            ∑ i, ∑ j ∈ (window i).erase i, ξ.real {x | x i = true ∧ x j = true}) +
        min 1 ((intensity ξ : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap
            (fun (x : Fin 3 → Bool) (j : {j // j ∉ window i}) ↦ x j) inferInstance] x -
              ξ.real {x | x i = true}| ∂ξ) - 0.289| < 0.0005 := by
  have hint : (intensity ξ : ℝ) = 321 / 1000 := by
    rw [hξ, PoissonTwoStateChain.intensity_threeStates hν ha hb]
    norm_num
  rw [sum_measureReal_mul_eq hν ha hb hξ, sum_measureReal_and_eq hν ha hb hξ,
    sum_integral_abs_condExp_sub_eq_nine_div hν ha hb hξ, hint,
    min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num)
      (by norm_num))]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 PoissonTwoStateChain.abs_exp_neg_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-- For the same chain, the theorem of Arratia, Goldstein and Gordon shows that the law of the
number of visits to `true` in the first three states is within `0.29` of the Poisson law with the
same mean, in the total variation distance with values in `[0, 2]`. -/
theorem tvDist_occurrences_le (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤ 29 / 100 := by
  have := isProbabilityMeasure_of_eq_map hξ
  refine (tvDist_le_of_neighbourhoods ξ window fun i ↦ by simp).trans ?_
  linarith [(abs_lt.1 (abs_bound_sub_lt hν ha hb hξ)).2]

end TauCeti.Examples.ThreeStates
