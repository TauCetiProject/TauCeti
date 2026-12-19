/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# One success among independent Bernoulli trials

The event that the unique success lies in a specified set is a disjoint union of singleton
assignments. Upper bounds on the success probabilities bound the cost of requiring every other
trial to fail, even when the trials have different probabilities.

For trials `a, …, n - 1` with success probabilities `p a, …, p (n - 1)`,
`TauCeti.oneSuccessProb p a n` is the sum over `k` of `p k` times the product of `1 - p j` over
the other trials `j`, the probability of exactly one success when the success events are
independent and null-measurable with probabilities `p j`
(`ProbabilityTheory.iIndepSet.measureReal_card_filter_eq_one_eq_oneSuccessProb`). For `a < n` it
obeys the recursion
`oneSuccessProb p a n = (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ (1 - p j)`, the product
over `a < j < n`, according to whether trial `a` fails or is the only success. When `p j ≠ 1` for
every trial, it is the product `∏ (1 - p j)` times the sum of the odds `p j / (1 - p j)`; for
independent trials this product is the probability of no success.

## Main definitions

* `TauCeti.oneSuccessProb p a n`: the probability of exactly one success among independent trials
  `a, …, n - 1` with success probabilities `p`.

## Main results

* `ProbabilityTheory.measureReal_pi_bernoulliMeasure_existsUnique_mem`: the probability that
  exactly one of independent Bernoulli trials succeeds, at an index in a given set.
* `TauCeti.oneSuccessProb_nonneg`: for success probabilities in `[0, 1]`, `oneSuccessProb` is
  nonnegative.
* `TauCeti.oneSuccessProb_of_lt`: for `a < n`, the recursion for `oneSuccessProb` in its first
  trial.
* `TauCeti.oneSuccessProb_eq_prod_mul_sum_div`: the factorization of `oneSuccessProb` into the
  probability of no success and the sum of the odds.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, for the
  factorization into the probability of no success and the sum of the odds.
-/

public section

open Finset MeasureTheory Set

namespace ProbabilityTheory

open Classical in
/-- For independent Bernoulli trials with probabilities `p`, the probability that exactly one
trial succeeds and its index belongs to `s` is the sum of the corresponding assignment masses. -/
theorem measureReal_pi_bernoulliMeasure_existsUnique_mem {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (s : Finset ι) :
    (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
        {x | ∃ i ∈ s, ∀ j, x j = true ↔ j = i} =
      ∑ i ∈ s, (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (1 - (p j : ℝ)) := by
  classical
  let a (i : ι) (j : ι) := decide (j = i)
  have ha : Function.Injective a := by
    intro i j h
    simpa [a] using (congrFun h i).symm
  have he : {x | ∃ i ∈ s, ∀ j, x j = true ↔ j = i} = ⋃ i ∈ s, {a i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    refine exists_congr (fun i ↦ and_congr_right fun _ ↦ ?_)
    rw [funext_iff]
    exact forall_congr' fun j ↦ by
      by_cases h : j = i <;> cases x j <;> simp [a, h]
  rw [he, measureReal_biUnion_finset (fun i _ j _ hij ↦ disjoint_singleton.mpr (ha.ne hij))
    (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [← measureReal_def]
  congr 1
  · simp [a]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [a, (mem_erase.mp hj).1]

/-- If all trial probabilities are at most `δ` and those in `s` are at least `q`, the probability
of a unique success in `s` is at least `|s| * q * (1 - δ) ^ (|ι| - 1)`. -/
theorem le_measureReal_pi_bernoulliMeasure_existsUnique_mem {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (s : Finset ι) {q : ℝ} (δ : unitInterval)
    (hq : ∀ i ∈ s, q ≤ (p i : ℝ)) (hδ : ∀ i, (p i : ℝ) ≤ δ) :
    (s.card : ℝ) * q * (1 - (δ : ℝ)) ^ (Fintype.card ι - 1) ≤
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)).real
        {x | ∃ i ∈ s, ∀ j, x j = true ↔ j = i} := by
  classical
  rw [measureReal_pi_bernoulliMeasure_existsUnique_mem, mul_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hnonneg : 0 ≤ 1 - (δ : ℝ) := unitInterval.one_sub_nonneg δ
  calc
    _ ≤ (p i : ℝ) * (1 - (δ : ℝ)) ^ (Fintype.card ι - 1) := by gcongr; exact hq i hi
    _ ≤ _ := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (mem_univ i), ← Finset.prod_const]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) (fun j _ ↦ sub_le_sub_left (hδ j) 1))
        (unitInterval.nonneg (p i))

end ProbabilityTheory

namespace TauCeti

variable {p : ℕ → ℝ} {a n : ℕ}

/-- The probability of exactly one success among independent trials `a, …, n - 1` with success
probabilities `p a, …, p (n - 1)`: the sum over `k` of `p k` times the product of `1 - p j` over
the other trials `j`. It is `0` when `n ≤ a`. -/
def oneSuccessProb (p : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico a n, p k * ∏ j ∈ (Finset.Ico a n).erase k, (1 - p j)

/-- The probability of exactly one success as a sum over the trials. -/
theorem oneSuccessProb_def (p : ℕ → ℝ) (a n : ℕ) :
    oneSuccessProb p a n =
      ∑ k ∈ Finset.Ico a n, p k * ∏ j ∈ (Finset.Ico a n).erase k, (1 - p j) :=
  (rfl)

/-- With no trials there is no success. -/
@[simp]
theorem oneSuccessProb_of_le (h : n ≤ a) : oneSuccessProb p a n = 0 := by
  simp [oneSuccessProb_def, Finset.Ico_eq_empty_of_le h]

/-- A single trial has exactly one success with its success probability. -/
@[simp]
theorem oneSuccessProb_self_add_one (p : ℕ → ℝ) (a : ℕ) : oneSuccessProb p a (a + 1) = p a := by
  simp [oneSuccessProb_def]

/-- For success probabilities in `[0, 1]`, the probability of exactly one success is
nonnegative. -/
theorem oneSuccessProb_nonneg (hp₀ : ∀ j ∈ Finset.Ico a n, 0 ≤ p j)
    (hp₁ : ∀ j ∈ Finset.Ico a n, p j ≤ 1) : 0 ≤ oneSuccessProb p a n :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (hp₀ k hk)
    (Finset.prod_nonneg fun j hj ↦ sub_nonneg.2 (hp₁ j (Finset.mem_of_mem_erase hj)))

/-- **The recursion for the probability of exactly one success.** For `a < n`, among trials
`a, …, n - 1` there is exactly one success when trial `a` fails and exactly one of the later
trials succeeds, or when trial `a` succeeds and all later trials fail. -/
theorem oneSuccessProb_of_lt (h : a < n) :
    oneSuccessProb p a n =
      (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) := by
  have hnotMem : a ∉ Finset.Ico (a + 1) n := by simp
  calc oneSuccessProb p a n
      = p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) +
          ∑ k ∈ Finset.Ico (a + 1) n, p k * ∏ j ∈ insert a ((Finset.Ico (a + 1) n).erase k),
            (1 - p j) := by
        -- Split off the first trial `a`.
        rw [oneSuccessProb_def, ← Finset.insert_Ico_add_one_left_eq_Ico h,
          Finset.sum_insert hnotMem, Finset.erase_insert hnotMem]
        refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
        rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hk hnotMem).symm]
    _ = (1 - p a) * oneSuccessProb p (a + 1) n + p a * ∏ j ∈ Finset.Ico (a + 1) n, (1 - p j) := by
        -- Factor `1 - p a` out of the later terms.
        rw [oneSuccessProb_def, Finset.mul_sum, add_comm]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Finset.prod_insert (by simp)]
        ring

/-- **The odds factorization.** If `p j ≠ 1` for every trial `j` among `a, …, n - 1`, then
`oneSuccessProb p a n` is the product `∏ (1 - p j)` times the sum of the odds `p j / (1 - p j)`.
When the trials are independent with success probabilities `p j`, this says that the probability
of exactly one success is the probability of no success times the sum of the odds.

See Bruss, *Sum the odds to one and stop*, the proof of Theorem 1. -/
theorem oneSuccessProb_eq_prod_mul_sum_div (hp : ∀ j ∈ Finset.Ico a n, p j ≠ 1) :
    oneSuccessProb p a n =
      (∏ j ∈ Finset.Ico a n, (1 - p j)) * ∑ j ∈ Finset.Ico a n, p j / (1 - p j) := by
  rw [oneSuccessProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : 1 - p k ≠ 0 := sub_ne_zero.2 (hp k hk).symm
  rw [← Finset.mul_prod_erase _ _ hk]
  field_simp

end TauCeti
