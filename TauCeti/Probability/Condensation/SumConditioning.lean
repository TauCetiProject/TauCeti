/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.Probability.ConditionalProbability

/-!
# A word of independent letters conditioned on its sum

A word of `n` independent letters of law `μ` on `ℕ` has the product law `wordLaw μ n`. Its sum has
the law `TauCeti.iidSumLaw μ n`, with the real atom `sumMass μ n k` at `k`. The law of the word
given that its sum is `k` is `sumCond μ n k`. This file gives the atoms of `sumCond μ n k`, the
convolution identity for the atoms `sumMass μ n k`, and the conditional probability of a prescribed
prefix of the word. These finite identities are the starting point for the local estimates on
`sumMass` and for the analysis of the conditioned word, for instance after deleting its largest
letter.

## Main definitions

* `TauCeti.Condensation.wordLaw μ n`: the product law of `n` independent letters of law `μ`.
* `TauCeti.Condensation.sumMass μ n k`: the real mass of `{k}` under `TauCeti.iidSumLaw μ n`.
* `TauCeti.Condensation.sumCond μ n k`: the law of the word conditioned on the sum `k`.

## Main statements

* `TauCeti.Condensation.sumMass_eq_wordLaw_real`: `sumMass μ n k` is the real mass of the words
  of sum `k`.
* `TauCeti.Condensation.wordLaw_setOf_sum_eq_ne_top`: for σ-finite `μ`, the words of sum `k` have
  finite mass.
* `TauCeti.Condensation.sumCond_real_singleton`: at a word `w` of sum `k`, the atom of
  `sumCond μ n k` is `(∏ i, μ.real {w i}) / sumMass μ n k`, and it is `0` at the other words.
* `TauCeti.Condensation.isProbabilityMeasure_sumCond` and
  `TauCeti.Condensation.sumCond_eq_zero_iff`: `sumCond μ n k` is a probability measure when
  `0 < sumMass μ n k`, and it is the zero measure exactly when `sumMass μ n k = 0`.
* `TauCeti.Condensation.sumCond_map_piCongrLeft`: `sumCond μ n k` is invariant under each
  permutation of the coordinates.
* `TauCeti.Condensation.sumMass_add`: the convolution identity
  `sumMass μ (n + r) k = ∑_{i + j = k} sumMass μ n i * sumMass μ r j`.
* `TauCeti.Condensation.wordLaw_take_sum`: the joint mass of a prefix and the sum, in `[0, ∞]`.
* `TauCeti.Condensation.wordLaw_real_take_sum` and `TauCeti.Condensation.sumCond_real_take`: the
  prefix formula. For `r ≤ n` and a prefix `u` of length `r` with sum `j ≤ k`, the probability under
  `sumCond μ n k` that the word starts with `u` is
  `(∏ i, μ.real {u i}) * sumMass μ (n - r) (k - j) / sumMass μ n k`, and it is `0` if `j > k`.

## References

* S. Janson, *Simply generated trees, conditioned Galton-Watson trees, random allocations and
  condensation*, Probability Surveys **9** (2012), pp. 103-252. The prefix formula is (11.7),
  pp. 136-137.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Condensation

/-- The law of a word of `n` independent letters of law `μ`. -/
noncomputable abbrev wordLaw (μ : Measure ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ μ

/-- The real mass of `{k}` under the law of the sum of `n` independent letters of law `μ`. -/
noncomputable def sumMass (μ : Measure ℕ) (n k : ℕ) : ℝ := (TauCeti.iidSumLaw μ n).real {k}

/-- The law of a word of `n` independent letters of law `μ` conditioned on the sum `k`. It is the
zero measure when the event has mass `0`. -/
noncomputable def sumCond (μ : Measure ℕ) (n k : ℕ) : Measure (Fin n → ℕ) :=
  (wordLaw μ n)[|{w : Fin n → ℕ | (∑ i, w i) = k}]

theorem sumMass_def (μ : Measure ℕ) (n k : ℕ) :
    sumMass μ n k = (TauCeti.iidSumLaw μ n).real {k} :=
  (rfl)

theorem sumCond_def (μ : Measure ℕ) (n k : ℕ) :
    sumCond μ n k = (wordLaw μ n)[|{w : Fin n → ℕ | (∑ i, w i) = k}] :=
  (rfl)

variable {μ : Measure ℕ}

/-- The atom `sumMass μ n k` is the real mass of the words of sum `k`. -/
theorem sumMass_eq_wordLaw_real (n k : ℕ) :
    sumMass μ n k = (wordLaw μ n).real {w | ∑ i, w i = k} := by
  rw [sumMass_def, iidSumLaw_def, map_measureReal_apply .of_discrete (measurableSet_singleton k),
    preimage_singleton]

/-- The conditional atom formula: at a word `w` of sum `k`, the atom of `sumCond μ n k` is the
product of the atoms of the letters divided by `sumMass μ n k`, and it is `0` at the other
words. This includes the case `sumMass μ n k = 0`, where both sides are `0`. -/
theorem sumCond_real_singleton [SigmaFinite μ] (n k : ℕ) (w : Fin n → ℕ) :
    (sumCond μ n k).real {w} =
      if (∑ i, w i) = k then (∏ i, μ.real {w i}) / sumMass μ n k else 0 := by
  rw [sumCond_def, cond_pi_real_singleton, sumMass_eq_wordLaw_real]
  simp only [mem_ofPred_eq]

/-- The conditioned law `sumCond μ n k` is a probability measure when `0 < sumMass μ n k`. -/
theorem isProbabilityMeasure_sumCond {n k : ℕ} (h : 0 < sumMass μ n k) :
    IsProbabilityMeasure (sumCond μ n k) := by
  rw [sumMass_eq_wordLaw_real, measureReal_def, ENNReal.toReal_pos_iff] at h
  exact cond_isProbabilityMeasure_of_finite h.1.ne' h.2.ne

/-- The conditioned law `sumCond μ n k` is the zero measure exactly when `sumMass μ n k = 0`. -/
theorem sumCond_eq_zero_iff {n k : ℕ} : sumCond μ n k = 0 ↔ sumMass μ n k = 0 := by
  rw [sumCond_def, cond_eq_zero, sumMass_eq_wordLaw_real, measureReal_def,
    ENNReal.toReal_eq_zero_iff, or_comm]

/-- The conditioned law `sumCond μ n k` is invariant under each permutation `σ` of the
coordinates. -/
theorem sumCond_map_piCongrLeft [SigmaFinite μ] (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (sumCond μ n k).map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℕ) σ) = sumCond μ n k := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℕ) σ
  have hS : e ⁻¹' {w : Fin n → ℕ | ∑ i, w i = k} = {w | ∑ i, w i = k} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq]
    rw [← Equiv.sum_comp σ]
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hmap : (wordLaw μ n).map e = wordLaw μ n :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ).map_eq
  conv_lhs => rw [sumCond_def, ← hS]
  rw [e.measurableEmbedding.map_cond_preimage, hmap, sumCond_def]

/-! ### Sums of two blocks and prefixes -/

/-- For σ-finite `μ`, the set of words of sum `k` has finite mass, since it is finite. So
`sumMass μ n k`, the `toReal` of this mass, is positive exactly when the mass is nonzero. -/
theorem wordLaw_setOf_sum_eq_ne_top [SigmaFinite μ] (n k : ℕ) :
    wordLaw μ n {w | ∑ i, w i = k} ≠ ∞ :=
  ((Finset.Nat.antidiagonalTuple n k).finite_toSet.subset fun _ hw ↦
    Finset.Nat.mem_antidiagonalTuple.2 hw).measure_lt_top_of_sigmaFinite.ne

/-- The sum of no letters is `0`. -/
@[simp]
theorem sumMass_zero (k : ℕ) : sumMass μ 0 k = if k = 0 then 1 else 0 := by
  rw [sumMass_def, iidSumLaw_zero, Measure.dirac_real_apply]
  simp [Set.indicator, eq_comm]

/-- The sum of one letter has the law of the letter. -/
@[simp]
theorem sumMass_one (k : ℕ) : sumMass μ 1 k = μ.real {k} := by
  rw [sumMass_def, iidSumLaw_one]

/-- The convolution identity for the atoms of the sum: the atom of the sum of `n + r` letters at
`k` is `∑_{j ≤ k} sumMass μ n j * sumMass μ r (k - j)`, written as a sum over the antidiagonal. -/
theorem sumMass_add [SigmaFinite μ] (n r k : ℕ) :
    sumMass μ (n + r) k = ∑ p ∈ Finset.antidiagonal k, sumMass μ n p.1 * sumMass μ r p.2 := by
  -- A word of length `n + r` is the concatenation of its first `n` and its last `r` letters, and
  -- it has sum `k` exactly when the sums `(i, j)` of the two blocks satisfy `i + j = k`.
  have hsplit :
      (fun z : (Fin n → ℕ) × (Fin r → ℕ) ↦ Fin.append z.1 z.2) ⁻¹' {w | ∑ i, w i = k} =
        ⋃ p ∈ Finset.antidiagonal k,
          {a : Fin n → ℕ | ∑ i, a i = p.1} ×ˢ {b : Fin r → ℕ | ∑ j, b j = p.2} := by
    ext z
    simp [Fin.sum_univ_add]
  have hdisj : (↑(Finset.antidiagonal k) : Set (ℕ × ℕ)).PairwiseDisjoint fun p ↦
      {a : Fin n → ℕ | ∑ i, a i = p.1} ×ˢ {b : Fin r → ℕ | ∑ j, b j = p.2} := by
    intro p _ q _ hpq
    refine Set.disjoint_left.2 fun x hp hq ↦ hpq ?_
    simp only [mem_prod, mem_ofPred_eq] at hp hq
    exact Prod.ext (hp.1 ▸ hq.1) (hp.2 ▸ hq.2)
  rw [sumMass_eq_wordLaw_real, measureReal_def,
    ← (measurePreserving_finAppend fun _ ↦ μ).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet,
    hsplit, measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete,
    ENNReal.toReal_sum fun _ _ ↦ ?_]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.prod_prod, ENNReal.toReal_mul, sumMass_eq_wordLaw_real, sumMass_eq_wordLaw_real,
      measureReal_def, measureReal_def]
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (wordLaw_setOf_sum_eq_ne_top _ _) (wordLaw_setOf_sum_eq_ne_top _ _)

/-- The joint mass of a prefix and the sum in `[0, ∞]`: for `r ≤ n` and a prefix `u` of length `r`,
the words of length `n` whose first `r` letters are `u` and whose sum is `k` have mass
`∏ i, μ {u i}` times the mass of the words of length `n - r` which complete the sum of `u` to
`k`. -/
theorem wordLaw_take_sum [SigmaFinite μ] {r n : ℕ} (h : r ≤ n) (k : ℕ) (u : Fin r → ℕ) :
    wordLaw μ n {w | Fin.take r h w = u ∧ ∑ i, w i = k} =
      (∏ i, μ {u i}) * wordLaw μ (n - r) {v | ∑ i, u i + ∑ j, v j = k} := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  -- A word of length `r + s` is the concatenation of a prefix `a` of length `r` and a suffix `b`
  -- of length `s`. It starts with `u` and has sum `k` exactly when `a = u` and the sums of `u` and
  -- `b` add up to `k`.
  have htake (a : Fin r → ℕ) (b : Fin s → ℕ) : Fin.take r h (Fin.append a b) = a :=
    (Fin.take_append_left r le_rfl a b).trans (Fin.take_eq_self a)
  have hset : (fun z : (Fin r → ℕ) × (Fin s → ℕ) ↦ Fin.append z.1 z.2) ⁻¹'
      {w | Fin.take r h w = u ∧ ∑ i, w i = k} =
      {u} ×ˢ {v : Fin s → ℕ | ∑ i, u i + ∑ j, v j = k} := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_ofPred_eq, htake, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, mem_prod, mem_singleton_iff]
    exact and_congr_right fun ha ↦ ha ▸ Iff.rfl
  rw [Nat.add_sub_cancel_left, ← (measurePreserving_finAppend fun _ ↦ μ).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet, hset, Measure.prod_prod, Measure.pi_singleton]

/-- The joint mass of a prefix and the sum: for `r ≤ n` and a prefix `u` of length `r` with sum
`j`, the words of length `n` whose first `r` letters are `u` and whose sum is `k` have real mass
`(∏ i, μ.real {u i}) * sumMass μ (n - r) (k - j)` under `wordLaw μ n` when `j ≤ k`, and mass `0`
when `j > k`. -/
theorem wordLaw_real_take_sum [SigmaFinite μ] {r n : ℕ} (h : r ≤ n) (k : ℕ) (u : Fin r → ℕ) :
    (wordLaw μ n).real {w | Fin.take r h w = u ∧ ∑ i, w i = k} =
      if ∑ i, u i ≤ k then (∏ i, μ.real {u i}) * sumMass μ (n - r) (k - ∑ i, u i) else 0 := by
  rw [measureReal_def, wordLaw_take_sum]
  split_ifs with hk
  · have hv : {v : Fin (n - r) → ℕ | ∑ i, u i + ∑ j, v j = k} = {v | ∑ j, v j = k - ∑ i, u i} := by
      ext v
      simp only [mem_ofPred_eq]
      omega
    rw [hv, ENNReal.toReal_mul, ENNReal.toReal_prod, sumMass_eq_wordLaw_real]
    simp only [measureReal_def]
  · have hv : {v : Fin (n - r) → ℕ | ∑ i, u i + ∑ j, v j = k} = ∅ :=
      eq_empty_of_forall_notMem fun v (hv : ∑ i, u i + ∑ j, v j = k) ↦
        hk (hv ▸ Nat.le_add_right _ _)
    rw [hv, measure_empty, mul_zero, ENNReal.toReal_zero]

/-- The prefix formula: for `r ≤ n` and a prefix `u` of length `r` with sum `j`, the
probability under `sumCond μ n k` that the first `r` letters are `u` is
`(∏ i, μ.real {u i}) * sumMass μ (n - r) (k - j) / sumMass μ n k` when `j ≤ k`, and `0` when
`j > k`. This includes the case `sumMass μ n k = 0`, where both sides are `0`. -/
theorem sumCond_real_take [SigmaFinite μ] {r n : ℕ} (h : r ≤ n) (k : ℕ) (u : Fin r → ℕ) :
    (sumCond μ n k).real {w | Fin.take r h w = u} =
      if ∑ i, u i ≤ k then
        (∏ i, μ.real {u i}) * sumMass μ (n - r) (k - ∑ i, u i) / sumMass μ n k
      else 0 := by
  rw [sumCond_def, measureReal_def, cond_apply .of_discrete,
    inter_comm {w : Fin n → ℕ | ∑ i, w i = k}, ← ofPred_and]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← sumMass_eq_wordLaw_real, wordLaw_real_take_sum]
  split_ifs <;> simp [div_eq_inv_mul]

end TauCeti.Condensation
