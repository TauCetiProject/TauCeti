/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.Approximation.Poisson.NeighbourhoodDependence
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# The terms `b₁`, `b₂` and `b₃` for three states of a Markov chain

The theorem of Arratia, Goldstein and Gordon bounds the distance between the law of a number of
indicators and the Poisson law with the same mean `λ` by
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
`b₃ = 0.0036` and the bound `0.289`.

## Main statements

* `TauCeti.Examples.ThreeStates.sum_integral_abs_condExp_sub_eq`: the value of `b₃` for every chain.
* `TauCeti.Examples.ThreeStates.sum_integral_abs_condExp_sub_eq_nine_div`: its value `9/2500` for
  the chain above.
* `TauCeti.Examples.ThreeStates.abs_bound_sub_lt`: the bound for this chain is `0.289`, to three
  decimal places.

## References

* Richard Arratia, Larry Goldstein and Louis Gordon, *Two moments suffice for Poisson
  approximations: the Chen-Stein method*, Annals of Probability 17 (1989), 9-25, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.ThreeStates

/-- The times `0, 1, 2` at distance at most `1` from the time `i`. -/
def window (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter fun j ↦ (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1

/-- Membership in the window of a time. -/
@[simp]
theorem mem_window {i j : Fin 3} : j ∈ window i ↔ (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1 := by
  simp [window]

private theorem window_zero : window 0 = {0, 1} := by decide

private theorem window_one : window 1 = {0, 1, 2} := by decide

private theorem window_two : window 2 = {1, 2} := by decide

variable {ν : Measure Bool} [IsProbabilityMeasure ν] {a b : unitInterval}
  {ξ : Measure (Fin 3 → Bool)}

/-- The law of the first three states is a probability measure. -/
private theorem isProbabilityMeasure
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    IsProbabilityMeasure ξ :=
  hξ ▸ (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable (by fun_prop))).2 inferInstance

/-- The probability of starting at `false`. -/
private theorem measureReal_false : ν.real {false} = 1 - ν.real {true} := by
  rw [measureReal_singleton_false, probReal_univ]

omit [IsProbabilityMeasure ν] in
/-- The probability of a path of three states. -/
private theorem measureReal_singleton
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i)
    (x : Fin 3 → Bool) :
    ξ.real {x} = ν.real {x 0} * ((twoStateChain a b (x 0)).real {x 1} *
      (twoStateChain a b (x 1)).real {x 2}) := by
  rw [hξ, measureReal_def, markovChainLaw_map_prefix_apply_singleton]
  simp [Fin.prod_univ_two, measureReal_def]

/-- The probability of an event about three states, as a sum over the paths. -/
private theorem measureReal_eq_sum
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i)
    (S : Set (Fin 3 → Bool)) [DecidablePred (· ∈ S)] :
    ξ.real S = ∑ r, ∑ s, ∑ t, if ![r, s, t] ∈ S then
      ν.real {r} * ((twoStateChain a b r).real {s} * (twoStateChain a b s).real {t}) else 0 := by
  have := isProbabilityMeasure hξ
  have hS : S = (({x | x ∈ S} : Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by simp
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    ⟨fun q ↦ ![q.1, q.2.1, q.2.2], fun x ↦ (x 0, x 1, x 2), fun _ ↦ rfl,
      fun x ↦ by ext i; fin_cases i <;> rfl⟩
  conv_lhs => rw [hS, ← sum_measureReal_singleton, Finset.sum_filter, ← e.sum_comp]
  have he (r s t : Bool) : e (r, s, t) = ![r, s, t] := rfl
  simp only [Fintype.sum_prod_type, measureReal_singleton hξ, he, Matrix.cons_val]

/-- The success probabilities of the three states. -/
private theorem measureReal_apply
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true} = ν.real {true} ∧
      ξ.real {x | x 1 = true} = a + (1 - a - b) * ν.real {true} ∧
      ξ.real {x | x 2 = true} =
        a + (1 - a - b) * (a + (1 - a - b) * ν.real {true}) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [measureReal_eq_sum hξ]
    simp [measureReal_false]
    ring

/-- The joint success probabilities of two of the three states. -/
private theorem measureReal_apply_and_apply
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ξ.real {x | x 0 = true ∧ x 1 = true} = ν.real {true} * (1 - b) ∧
      ξ.real {x | x 1 = true ∧ x 2 = true} = (a + (1 - a - b) * ν.real {true}) * (1 - b) ∧
      ξ.real {x | x 0 = true ∧ x 2 = true} =
        ν.real {true} * (a + (1 - a - b) * (1 - b)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [measureReal_eq_sum hξ]
    simp [measureReal_false]
    ring

/-- **The term `b₃` for three states of a chain.** If the chain starts at `true` with probability
`p`, enters `true` with probability `a` and leaves it with probability `b`, then `b₃` for the
windows of radius `1` is `4 p (1 - p) (1 - a - b)²`. -/
theorem sum_integral_abs_condExp_sub_eq
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    ∑ i, ∫ x, |ξ[fun x ↦ ((x i).toNat : ℝ) | MeasurableSpace.comap
        (fun (x : Fin 3 → Bool) (j : {j // j ∉ window i}) ↦ x j) inferInstance] x -
          ξ.real {x | x i = true}| ∂ξ =
      4 * (ν.real {true} * (1 - ν.real {true})) * (1 - a - b) ^ 2 := by
  have := isProbabilityMeasure hξ
  obtain ⟨h0, -, h2⟩ := measureReal_apply hξ
  obtain ⟨-, -, h02⟩ := measureReal_apply_and_apply hξ
  have hcov : ξ.real {x | x 0 = true ∧ x 2 = true} -
      ξ.real {x | x 0 = true} * ξ.real {x | x 2 = true} =
        ν.real {true} * (1 - ν.real {true}) * (1 - a - b) ^ 2 := by
    rw [h02, h0, h2]
    ring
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

/-- For the same chain, the mean number of visits to `true` in the first three states is
`321/1000`. -/
private theorem coe_intensity_eq (hν : ν.real {true} = 1 / 10)
    (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 4 / 5)
    (hξ : ξ = (markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i) :
    (intensity ξ : ℝ) = 321 / 1000 := by
  obtain ⟨h0, h1, h2⟩ := measureReal_apply hξ
  rw [coe_intensity, Fin.sum_univ_three, h0, h1, h2, hν, ha, hb]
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
  obtain ⟨h01, h12, -⟩ := measureReal_apply_and_apply hξ
  have h10 : ξ.real {x | x 1 = true ∧ x 0 = true} = ν.real {true} * (1 - b) := by
    simpa only [and_comm] using h01
  have h21 : ξ.real {x | x 2 = true ∧ x 1 = true} =
      (a + (1 - a - b) * ν.real {true}) * (1 - b) := by simpa only [and_comm] using h12
  have hE0 : (window 0).erase 0 = {1} := by decide
  have hE1 : (window 1).erase 1 = {0, 2} := by decide
  have hE2 : (window 2).erase 2 = {1} := by decide
  rw [Fin.sum_univ_three, hE0, hE1, hE2]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
    Fin.reduceEq, not_false_eq_true, h01, h10, h12, h21, hν, ha, hb]
  norm_num

/-- For the same chain, the bound of Arratia, Goldstein and Gordon,
`2 ((1 - e^(-λ)) / λ · (b₁ + b₂) + min(1, λ^(-1/2)) · b₃)`, is `0.289`, to three decimal places. -/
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
  rw [sum_measureReal_mul_eq hν ha hb hξ, sum_measureReal_and_eq hν ha hb hξ,
    sum_integral_abs_condExp_sub_eq_nine_div hν ha hb hξ, coe_intensity_eq hν ha hb hξ,
    min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num)
      (by norm_num))]
  have h := Real.exp_bound (x := -(321 / 1000)) (by norm_num [abs_of_pos]) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

end TauCeti.Examples.ThreeStates
