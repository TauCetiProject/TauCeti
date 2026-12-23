/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.MeasureTheory.Measure.Real

/-!
# First-passage decompositions for independent families

Let `X` be an independent family indexed by a linearly ordered set of times and let `s` be a
finite set of times. For each `k ∈ s`, let `A k` be an event determined by the `X i` with `i < k`
and `B k` an event determined by the `X i` with `k ≤ i`. If `c ≤ P(B k)` for every `k ∈ s`, and
an event `T` happens whenever `A k` happens for the first time in `s` at time `k` and `B k`
happens as well, then

  `c * P(⋃ k ∈ s, A k) ≤ P(T)`.

Splitting the union at the first time `k ∈ s` at which `A k` happens gives disjoint events, and
the event that this first time is `k` is independent of `B k`. This is the common skeleton of the
maximal inequalities for partial sums of independent random variables: Ottaviani's inequality
takes for `A k` the event that the `k`-th partial sum is large and for `B k` the event that the
remaining increment is small, and Lévy's inequality for symmetric summands takes for `B k` the
event that the remaining increment is nonnegative.

## Main results

* `ProbabilityTheory.iIndepFun.mul_measureReal_biUnion_le`: the first-passage inequality above.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  proof of Theorem 2.5.5 (Kolmogorov's maximal inequality) and Exercise 2.5.9, p. 91.
-/

public section

open MeasureTheory TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [LinearOrder ι] {β : ι → Type*} {mΩ : MeasurableSpace Ω}
  [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} {X : ∀ i, Ω → β i}

/-- **First-passage inequality.** Let `X` be an independent family of measurable random
variables indexed by a linear order, and `s` a finite set of indices. Suppose that for every
`k ∈ s`, the event `A k` is determined by the `X i` with `i < k`, the event `B k` is determined by
the `X i` with `k ≤ i`, and `c ≤ P(B k)`. If `T` happens at every point of `A k ∩ B k` outside
the events `A j` with `j ∈ s` and `j < k`, then `c * P(⋃ k ∈ s, A k) ≤ P(T)`. -/
theorem mul_measureReal_biUnion_le (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    {s : Finset ι} {A B : ι → Set Ω} {T : Set Ω} {c : ℝ}
    (hA : ∀ k ∈ s, MeasurableSet[blockSigma X (Set.Iio k)] (A k))
    (hB : ∀ k ∈ s, MeasurableSet[blockSigma X (Set.Ici k)] (B k))
    (hc : ∀ k ∈ s, c ≤ μ.real (B k))
    (hT : ∀ k ∈ s, ∀ ω ∈ A k, (∀ j ∈ s, j < k → ω ∉ A j) → ω ∈ B k → ω ∈ T) :
    c * μ.real (⋃ k ∈ s, A k) ≤ μ.real T := by
  have := hind.isProbabilityMeasure
  -- `D k`: among the times of `s`, the event `A k` happens for the first time at time `k`.
  let D (k : ι) : Set Ω := A k ∩ ⋂ j ∈ s.filter (· < k), (A j)ᶜ
  have hle (S : Set ι) : blockSigma X S ≤ mΩ := blockSigma_le S fun i _ ↦ hX i
  have hD (k : ι) (hk : k ∈ s) : MeasurableSet[blockSigma X (Set.Iio k)] (D k) :=
    (hA k hk).inter <| Finset.measurableSet_biInter _ fun j hj ↦
      (blockSigma_mono (Set.Iio_subset_Iio (Finset.mem_filter.1 hj).2.le) _
        (hA j (Finset.mem_filter.1 hj).1)).compl
  have hprod (k : ι) (hk : k ∈ s) : μ.real (D k ∩ B k) = μ.real (D k) * μ.real (B k) := by
    have hindep := indep_blockSigma_of_disjoint hind hX (Set.Iio_disjoint_Ici (le_refl k))
    have h := (hindep.indepSet_of_measurableSet (hD k hk) (hB k hk)).measure_inter_eq_mul
    simp only [measureReal_def, h, ENNReal.toReal_mul]
  have hdisj : (s : Set ι).PairwiseDisjoint D := by
    intro k hk l hl hkl
    wlog h : k < l generalizing k l
    · exact (this hl hk hkl.symm (hkl.lt_or_gt.resolve_left h)).symm
    exact Set.disjoint_left.2 fun ω hωk hωl ↦
      Set.mem_iInter₂.1 hωl.2 k (Finset.mem_filter.2 ⟨hk, h⟩) hωk.1
  -- Every point of the union lies in the first-passage event of its first time.
  have hunion : ⋃ k ∈ s, A k = ⋃ k ∈ s, D k := by
    refine subset_antisymm (fun ω hω ↦ ?_) (Set.iUnion₂_mono fun k _ ↦ Set.inter_subset_left)
    classical
    obtain ⟨k, hk, hωk⟩ := Set.mem_iUnion₂.1 hω
    obtain ⟨m, hm, hmin⟩ := (s.filter (ω ∈ A ·)).exists_min_image id
      ⟨k, Finset.mem_filter.2 ⟨hk, hωk⟩⟩
    rw [Finset.mem_filter] at hm
    refine Set.mem_iUnion₂.2 ⟨m, hm.1, hm.2, Set.mem_iInter₂.2 fun j hj hωj ↦ ?_⟩
    rw [Finset.mem_filter] at hj
    exact (hmin j (Finset.mem_filter.2 ⟨hj.1, hωj⟩)).not_gt hj.2
  have hsub : ⋃ k ∈ s, D k ∩ B k ⊆ T := Set.iUnion₂_subset fun k hk ω ⟨⟨hωA, hωD⟩, hωB⟩ ↦
    hT k hk ω hωA (fun j hj hjk ↦ Set.mem_iInter₂.1 hωD j (Finset.mem_filter.2 ⟨hj, hjk⟩)) hωB
  calc c * μ.real (⋃ k ∈ s, A k)
      = ∑ k ∈ s, c * μ.real (D k) := by
        rw [hunion, measureReal_biUnion_finset hdisj fun k hk ↦ hle _ _ (hD k hk), Finset.mul_sum]
    _ ≤ ∑ k ∈ s, μ.real (D k) * μ.real (B k) := Finset.sum_le_sum fun k hk ↦ by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (hc k hk) measureReal_nonneg
    _ = μ.real (⋃ k ∈ s, D k ∩ B k) := by
        have hdisj' : (s : Set ι).PairwiseDisjoint fun k ↦ D k ∩ B k :=
          hdisj.mono fun k ↦ Set.inter_subset_left
        rw [measureReal_biUnion_finset hdisj' fun k hk ↦
          (hle _ _ (hD k hk)).inter (hle _ _ (hB k hk))]
        exact Finset.sum_congr rfl fun k hk ↦ (hprod k hk).symm
    _ ≤ μ.real T := measureReal_mono hsub

end ProbabilityTheory.iIndepFun
