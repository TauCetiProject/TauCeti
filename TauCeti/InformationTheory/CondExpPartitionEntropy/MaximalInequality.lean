/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy
public import TauCeti.Probability.Martingale.MaximalInequality.Indicator

/-!
# A maximal inequality for conditional information

Let `a : X → ι` be a label with finitely many values and measurable atoms, and let `ℱ` be a
filtration. The conditional information of `a` at `x` given `ℱ n` is
`-log condAtomProb μ (ℱ n) a (a x) x`. It exceeds `λ` at some time exactly when
`condAtomProb μ (ℱ n) a (a x) x < exp (-λ)` for some `n`, and the measure of this event is at most
`card ι * exp (-λ) * μ univ`, uniformly in the filtration. For each value `i` this is the maximal
inequality `TauCeti.measure_inter_setOf_exists_condExp_indicator_lt_le` for the atom `a ⁻¹' {i}`;
summing over the finitely many values gives the bound. This uniform bound on the supremum of the
conditional information is the input of the martingale proof of the Shannon–McMillan–Breiman
theorem.

## Main results

* `TauCeti.measure_setOf_exists_condAtomProb_lt_le`: the conditional probability of the atom of
  `a` containing `x` drops below `t` at some time on a set of measure at most
  `card ι * t * μ univ`.

## References

* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961), 612–614, the maximal lemma.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- **A maximal inequality for conditional information.** Let `a : X → ι` be a label with finitely
many values and measurable atoms, and let `ℱ` be a filtration. The set of points `x` at which the
conditional probability of the atom of `a` containing `x` drops below `t` at some time has measure
at most `card ι * t * μ univ`. With `t = exp (-λ)`, this bounds the measure of the set where the
conditional information `-log condAtomProb μ (ℱ n) a (a x) x` exceeds `λ` at some time. -/
theorem measure_setOf_exists_condAtomProb_lt_le [IsFiniteMeasure μ] [Fintype ι] {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) (t : ℝ) :
    μ {x | ∃ n, condAtomProb μ (ℱ n) a (a x) x < t} ≤
      Fintype.card ι * ENNReal.ofReal t * μ univ := by
  simp_rw [condAtomProb_def]
  calc μ {x | ∃ n, (μ[(a ⁻¹' {a x}).indicator 1 | ℱ n]) x < t}
      ≤ μ (⋃ i, a ⁻¹' {i} ∩ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < t}) :=
        measure_mono fun x hx ↦ mem_iUnion.2 ⟨a x, rfl, hx⟩
    _ ≤ ∑ i, μ (a ⁻¹' {i} ∩ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < t}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal t * μ univ :=
        Finset.sum_le_sum fun i _ ↦
          (measure_inter_setOf_exists_condExp_indicator_lt_le (ha i) ℱ t).trans
            (by gcongr; exact subset_univ _)
    _ = Fintype.card ι * ENNReal.ofReal t * μ univ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end TauCeti
