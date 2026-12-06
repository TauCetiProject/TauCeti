/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Analysis.Normed.Module.RademacherSum.SimpleRandomWalk
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Algebra.BigOperators.Ring.Int

/-!
# Endpoint probabilities of a simple random walk

The position of the walk driven by `ξ` is `partialSum ξ n`, the sum of its first `n` steps.
Finite path events have probability equal to their number of sign vectors divided by `2 ^ n`.
In particular, the endpoint `n - 2 * k` has probability `n.choose k / 2 ^ n`, and the return
probability at time `2 * n` is `n.centralBinom / 4 ^ n`.

The counting input is `TauCeti.card_filter_sum_units_eq_card_sub_two_mul_eq_choose`.
The probabilistic formulas are those of R. Durrett, *Probability: Theory and Examples*,
fifth edition, §4.9, equation (4.9.1).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

open scoped Classical in
/-- Every finite path event has the uniform sign-counting probability. The predicate may depend
on the whole vector of the first `n` steps, rather than just their sum. -/
theorem IsSimpleRandomWalk.measure_steps (h : IsSimpleRandomWalk P ξ) (n : ℕ)
    (s : Set (Fin n → ℤ)) :
    P {ω | (fun i : Fin n ↦ ξ i ω) ∈ s} =
      (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ (fun i ↦ (ε i : ℤ)) ∈ s).card /
        (2 : ℝ≥0∞) ^ n := by
  classical
  let : MeasurableSpace ℤˣ := ⊤
  let μ : Measure ℤˣ := Measure.uniformOfFinset Finset.univ
  have : IsProbabilityMeasure μ := ⟨by
    norm_num [μ, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
  have hμ : μ.map (fun u : ℤˣ ↦ (u : ℤ)) = signLaw := by
    simp only [μ, Measure.uniformOfFinset,
      Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac' Measurable.of_discrete]
    ext s
    simp [UnitsInt.univ, signLaw_eq, add_comm, ENNReal.smul_def]
  have hfin : Measure.pi (fun _ : Fin n ↦ μ) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin n → ℤˣ)) := by
    apply Measure.ext_of_singleton
    intro ε
    rw [Measure.pi_singleton]
    simp only [μ, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [ENNReal.inv_pow]
  have hmap : (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → ℤˣ))).map
      (fun ε i ↦ (ε i : ℤ)) = Measure.pi (fun _ : Fin n ↦ signLaw) := by
    rw [← hfin, Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
    simp only [hμ]
  rw [(h.hasLaw_steps_fin n).measure_eq (MeasurableSet.of_discrete), ← hmap,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply]
  simp

/-- The probability of the endpoint with `k` down-steps. This holds also for `k > n`,
when the binomial coefficient and the event both vanish. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq_sub_two_mul
    (h : IsSimpleRandomWalk P ξ) (n k : ℕ) :
    P {ω | partialSum ξ n ω = (n : ℤ) - 2 * k} =
      (n.choose k : ℝ≥0∞) / 2 ^ n := by
  classical
  have hc := TauCeti.card_filter_sum_units_eq_card_sub_two_mul_eq_choose (ι := Fin n) k
  simp only [Fintype.card_fin] at hc
  have hprob := h.measure_steps n {s | ∑ i, s i = (n : ℤ) - 2 * k}
  simp only [Set.mem_ofPred_eq] at hprob
  rw [hc] at hprob
  convert hprob using 1
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, partialSum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n]

/-- The binomial law of a simple random walk, including the zero mass of endpoints outside
`[-n, n]` or of the wrong parity. The binomial index is the number of up-steps. -/
theorem IsSimpleRandomWalk.measure_partialSum_eq
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) (x : ℤ) :
    P {ω | partialSum ξ n ω = x} =
      if |x| ≤ n ∧ Even ((n : ℤ) + x) then
        (n.choose (((n : ℤ) + x) / 2).toNat : ℝ≥0∞) / 2 ^ n else 0 := by
  classical
  by_cases hx : |x| ≤ n ∧ Even ((n : ℤ) + x)
  · rw [ite_eq_left hx]
    have hb := abs_le.mp hx.1
    have he := Int.even_iff.mp hx.2
    have hk : (((n : ℤ) + x) / 2).toNat ≤ n := by omega
    have hx' : x = (n : ℤ) - 2 * (n - (((n : ℤ) + x) / 2).toNat : ℕ) := by omega
    have hprob := h.measure_partialSum_eq_sub_two_mul n
      (n - (((n : ℤ) + x) / 2).toNat)
    rw [← hx', Nat.choose_symm hk] at hprob
    exact hprob
  · rw [ite_eq_right hx]
    have hprob := h.measure_steps n {s | ∑ i, s i = x}
    have hempty : (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ ∑ i, (ε i : ℤ) = x) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ε _ hε
      apply hx
      rw [Int.sum_units_eq_card_sub_two_mul_card_filter, Fintype.card_fin] at hε
      have hc : (Finset.univ.filter fun i : Fin n ↦ ε i = -1).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ ε i = -1)
      exact ⟨abs_le.mpr (by constructor <;> omega), Int.even_iff.mpr (by omega)⟩
    simp only [Set.mem_ofPred_eq, hempty, Finset.card_empty, Nat.cast_zero,
      ENNReal.zero_div] at hprob
    convert hprob using 1
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, partialSum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n]

/-- At even times, the return probability is the central binomial coefficient divided by `4^n`. -/
theorem IsSimpleRandomWalk.measure_partialSum_two_mul_eq_zero
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} = (n.centralBinom : ℝ≥0∞) / 4 ^ n := by
  have hret := h.measure_partialSum_eq_sub_two_mul (2 * n) n
  norm_num [Nat.centralBinom_eq_two_mul_choose, pow_mul] at hret ⊢
  exact hret

/-- At odd times, a simple random walk cannot return to the origin. -/
@[simp] theorem IsSimpleRandomWalk.measure_partialSum_two_mul_add_one_eq_zero
    (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P {ω | partialSum ξ (2 * n + 1) ω = 0} = 0 := by
  rw [h.measure_partialSum_eq]
  simp

end TauCeti.Probability
