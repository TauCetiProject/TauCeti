/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.BurkeRosenblatt

/-!
# Two obstructions to the Burke–Rosenblatt theorem

On three states, observe only whether the state is zero. In both examples the stationary
chain lumps, although states 1 and 2 give different probabilities of stepping to 0.

* In the reversible example the chain started in equilibrium never visits 2, so the
  observed process cannot detect the transition from 2.
* In the full-support example the reversed chain gives states 1 and 2 equal probabilities
  of stepping to 0, while the forward chain violates detailed balance.

These examples separate the two hypotheses in the theorem of Burke and Rosenblatt
(as stated by Crane, Gutiérrez, Russell and Wildon, *Weak lumping of left-invariant
random walks on left cosets of finite groups*, Theorem 2.23).
-/

public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal NNReal

namespace TauCeti.Probability

-- For this partition it suffices to check reversed flow from the singleton block.
-- Stationarity gives the other block by subtraction.
private theorem lumpableFrom_not_stronglyLumpable (p : Fin 3 → PMF (Fin 3)) (π : PMF (Fin 3))
    (hinv : (ofPMF p).Invariant π.toMeasure)
    (hin : π 2 * p 0 1 = π 1 * p 0 2) (hout : p 1 0 ≠ p 2 0) :
    (ofPMF p).IsLumpableFrom (fun i ↦ decide (i = 0)) π.toMeasure ∧
      ¬ (ofPMF p).IsStronglyLumpable (fun i ↦ decide (i = 0)) := by
  let f := fun i : Fin 3 ↦ decide (i = 0)
  have ht : f ⁻¹' {true} = {0} := by ext; simp [f]
  have hf : f ⁻¹' {false} = {0}ᶜ := by ext; simp [f]
  let flow (i : Fin 3) (s : Set (Fin 3)) := ∫⁻ x in s, ofPMF p x {i} ∂π.toMeasure
  have hzero : π 2 * flow 1 {0} = π 1 * flow 2 {0} := by
    simp only [flow, lintegral_singleton, ofPMF_apply_singleton, ← mul_assoc, hin]
  have hsum (i : Fin 3) : flow i {0} + flow i {0}ᶜ = π i := by
    rw [← PMF.toMeasure_apply_singleton π i (measurableSet_singleton i)]
    simpa only [flow, lintegral_add_compl _ (measurableSet_singleton _),
      Measure.bind_apply (measurableSet_singleton i) (ofPMF p).aemeasurable] using
      congrArg (fun μ : Measure (Fin 3) ↦ μ {i}) hinv.def
  have hflow (b : Bool) : π 2 * flow 1 (f ⁻¹' {b}) = π 1 * flow 2 (f ⁻¹' {b}) := by
    cases b
    · have hfin : π 2 * flow 1 {0} ≠ ∞ := by
        apply ENNReal.mul_ne_top (π.apply_ne_top _)
        have h := π.apply_ne_top 1
        rw [← hsum 1] at h
        exact (ENNReal.add_ne_top.mp h).1
      rw [hf, ← ENNReal.add_right_inj hfin]
      rw [← mul_add, hsum, hzero, ← mul_add, hsum, mul_comm]
    · rwa [ht]
  constructor
  · refine isLumpableFrom_of_reversal (f := f) hinv ?_
    intro i j hij b
    simp only [PMF.toMeasure_apply_singleton π _ (measurableSet_singleton _)]
    by_cases heq : i = j
    · rw [heq]
    have hp : ∀ i j, f i = f j → i ≠ j → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
    rcases hp i j hij heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hflow b
    · exact (hflow b).symm
  · intro h
    have heq := (isStronglyLumpable_iff (ofPMF p) (f := f) .of_discrete).mp h 1 2 (by decide) true
    rw [ht, ofPMF_apply_singleton, ofPMF_apply_singleton] at heq
    exact hout heq

/-- A reversible chain can lump from a probability that misses one state without being
strongly lumpable. States 0 and 1 each choose uniformly between 0 and 1, and 2 goes to 0. -/
theorem exists_isReversible_isLumpableFrom_not_isStronglyLumpable :
    ∃ (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ) (π : Measure (Fin 3)),
      IsProbabilityMeasure π ∧ κ.IsReversible π ∧ π {2} = 0 ∧
      κ.IsLumpableFrom (fun i ↦ decide (i = 0)) π ∧
      ¬ κ.IsStronglyLumpable (fun i ↦ decide (i = 0)) := by
  let π := PMF.ofFintype (fun i ↦ (↑(![1/2, 1/2, 0] i : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_one]
    norm_num [Fin.sum_univ_succ])
  let p : Fin 3 → PMF (Fin 3) := ![π, π, PMF.pure 0]
  have hr : (ofPMF p).IsReversible π.toMeasure := by
    rw [isReversible_ofPMF_toMeasure_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, π, PMF.ofFintype_apply, PMF.pure_apply]
  refine ⟨ofPMF p, inferInstance, π.toMeasure, inferInstance, hr, ?_,
    lumpableFrom_not_stronglyLumpable p π hr.invariant ?_ ?_⟩
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [π]
  · simp [p, π]
  · norm_num [p, π, PMF.pure_apply]

/-- A stationary law of full support can give a Markov observation of a nonreversible
chain which fails the block condition. The stationary weights are proportional to
`(1,2,2)`, but the probabilities of stepping to 0 from 1 and 2 are `1/2` and `0`. -/
theorem exists_invariant_isLumpableFrom_not_isStronglyLumpable :
    ∃ (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ) (π : Measure (Fin 3)),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧ (∀ i, 0 < π {i}) ∧ ¬ κ.IsReversible π ∧
      κ.IsLumpableFrom (fun i ↦ decide (i = 0)) π ∧
      ¬ κ.IsStronglyLumpable (fun i ↦ decide (i = 0)) := by
  let π := PMF.ofFintype (fun i ↦ (↑(![1/5, 2/5, 2/5] i : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_one]
    norm_num [Fin.sum_univ_succ])
  let P : Fin 3 → Fin 3 → ℝ≥0 := ![![0, 1/2, 1/2], ![1/2, 0, 1/2], ![0, 3/4, 1/4]]
  let p (i : Fin 3) := PMF.ofFintype (fun j ↦ (P i j : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_one]
    fin_cases i <;> norm_num [P, Fin.sum_univ_succ])
  have hinv : (ofPMF p).Invariant π.toMeasure := by
    rw [invariant_ofPMF_toMeasure_iff]
    intro j
    simp only [tsum_fintype, π, p, PMF.ofFintype_apply, ← ENNReal.coe_mul,
      ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_inj]
    fin_cases j <;> norm_num [P, Fin.sum_univ_succ]
  have hpos (i : Fin 3) : 0 < π.toMeasure {i} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    fin_cases i <;> norm_num [π]
  obtain ⟨hl, hn⟩ := lumpableFrom_not_stronglyLumpable p π hinv
    (by simp [π, p, P]) (by norm_num [p, P])
  exact ⟨ofPMF p, inferInstance, π.toMeasure, inferInstance, hinv, hpos,
    fun hr ↦ hn (hl.isStronglyLumpable hr hpos .of_discrete), hl, hn⟩

end TauCeti.Probability
