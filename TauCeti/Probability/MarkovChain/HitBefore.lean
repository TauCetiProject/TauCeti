/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.HittingTime.Basic
public import TauCeti.Probability.Process.PathLaw.Filtration
public import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Order.WithBot

/-!
# First-step analysis of hitting probabilities

For sets `A` and `B` of states, let `τ_A` and `τ_B` be the first entrance times of `A` and `B` by
the coordinate process on path space, counting time zero. The probability
`h x = ℙ_x(τ_A < τ_B)` that the chain started at `x` enters `A` strictly before it enters `B` is
the basic hitting probability of potential theory: on a finite state space it solves the discrete
Dirichlet problem with boundary values `1` on `A \ B` and `0` on `B`. This file proves the two
facts behind that description, and their analogues for the joint law of the time and the place of
entrance into one set.

* **Boundary values.** `h x = 1` when `x ∈ A` and `x ∉ B`, and `h x = 0` when `x ∈ B`. An event
  `τ_A < τ_B` fails when both times are infinite.
* **First-step analysis.** Off `A ∪ B` the function `h` is harmonic for the chain:
  `h x = ∫ h dκ x`. Both entrance times of a path from `x ∉ A ∪ B` are one more than those of the
  path shifted by one step, including the value `⊤`, so the event is the shifted event, and the
  Markov property at time `1` averages `h` over the first step.

For the time and the place of entrance, let `X` be the coordinate process and let
`u m x = ℙ_x(τ_A = m, X_m ∈ B)` be the probability that the chain started at `x` enters `A` at time
`m` and at a point of `B`. The same first step gives `u (m + 1) x = ∫ u m dκ x` for `x ∉ A`. With
the boundary values, `u 0` the indicator of `A ∩ B` and `u (m + 1) x = 0` for `x ∈ A`, this
recursion in `m` determines the joint law of the entrance time, where it is finite, and the
entrance point.

The pathwise identities behind the first step are stated for the coordinate process: entrance
after time `m + 1` is entrance after time `m` by the shifted path, delayed by one step
(`TauCeti.Probability.hittingAfter_coord_succ`), and a process that is outside `s` at time `m`
enters `s` after time `m` exactly when it does so after time `m + 1`
(`MeasureTheory.hittingAfter_succ_of_notMem`).

## Main results

* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_lt_of_notMem`: first-step analysis,
  `ℙ_x(τ_A < τ_B) = ∫ ℙ_y(τ_A < τ_B) dκ x` for `x ∉ A ∪ B`.
* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one`: the same
  first-step analysis when `B` is only visited after time zero, `ℙ_x(τ_A < τ_B⁺) =
  ∫ ℙ_y(τ_A < τ_B) dκ x` for `x ∉ A`; for `B = {x}` this is the escape probability from `x`.
* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem` and
  `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem`: the boundary values.
* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_notMem`: first-step
  analysis of the joint law of the time and the place of entrance,
  `ℙ_x(τ_A = m + 1, X_(m+1) ∈ B) = ∫ ℙ_y(τ_A = m, X_m ∈ B) dκ x` for `x ∉ A`, with the values at
  time zero (`TauCeti.Probability.markovChainLaw_dirac_hittingAfter_eq_zero_and_mem`) and for
  `x ∈ A` (`TauCeti.Probability.markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_mem`).
* `TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_one` and
  `TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_of_notMem`: first-step analysis
  for any function of the first entrance time after time one, and of the first entrance time from
  a state outside `A`; `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem`
  is the form for the probability of entering `A` by a given time.
* `TauCeti.Probability.markovChainLaw_dirac_hittingAfter_ne_top_le`: a function that is at least `1`
  on `A` and superharmonic off `A` dominates the probability of ever entering `A`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Proposition 9.1 and its proof, (9.3)–(9.4).
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.1, (2.2).
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.3.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]

variable {κ} {A B : Set α}

/-- **First step from time one.** The probability that, after time one, the chain started at `x`
enters `A` strictly before `B` is the probability of entering `A` strictly before `B` from time
zero, averaged over the first step. -/
theorem markovChainLaw_dirac_hittingAfter_one_lt (hA : MeasurableSet A) (hB : MeasurableSet B)
    (x : α) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 1 < Function.hittingAfter ω B 1} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} ∂κ x := by
  have h := markovChainLaw_dirac_preimage_shift_iterate κ 1
    (measurableSet_hittingAfter_coord_lt hA hB 0 0) x
  rw [Function.iterate_one, pow_one] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, hittingAfter_coord_succ _ 0,
    WithTop.add_lt_add_iff_right WithTop.one_ne_top]

variable {x : α}

/-- **First-step analysis of escape probabilities.** For a state `x` outside `A`, the probability
that the chain started at `x` enters `A` strictly before it visits `B` after time zero is the
probability of entering `A` strictly before `B`, averaged over the first step. For `B = {x}` this
is the probability of reaching `A` before returning to `x`. -/
theorem markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hxA : x ∉ A) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 1} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} ∂κ x := by
  rw [← markovChainLaw_dirac_hittingAfter_one_lt hA hB x]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n) (s := A)
    ((not_congr hω).2 hxA)]

/-- **First-step analysis of hitting probabilities.** For a state `x` outside `A` and `B`, the
probability that the chain started at `x` enters `A` strictly before `B` is the average of the
same probability over the first step: the hitting probability is harmonic for the chain off
`A ∪ B`. -/
theorem markovChainLaw_dirac_hittingAfter_lt_of_notMem (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hxA : x ∉ A) (hxB : x ∉ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} ∂κ x := by
  rw [← markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one hA hB hxA]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hB x] with ω hω
  rw [hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n) (s := B)
    ((not_congr hω).2 hxB)]

/-- **First-step analysis of the joint law of the entrance time and the entrance point.** For a
state `x` outside `A`, the probability that the chain started at `x` first enters `A` at time
`n + 1`, and is then in `C`, is the probability of first entering `A` at time `n`, and being then in
`C`, averaged over the first step. -/
theorem markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_notMem (hA : MeasurableSet A)
    {C : Set α} (hC : MeasurableSet C) (hxA : x ∉ A) (n : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 = (n + 1 : ℕ) ∧ ω (n + 1) ∈ C} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 = n ∧ ω n ∈ C} ∂κ x := by
  have hE : MeasurableSet {ω : ℕ → α | Function.hittingAfter ω A 0 = n ∧ ω n ∈ C} :=
    (measurable_hittingAfter_coord hA 0 (measurableSet_singleton _)).inter
      (measurable_pi_apply n hC)
  have h := markovChainLaw_dirac_preimage_shift_iterate κ 1 hE x
  rw [Function.iterate_one, pow_one] at h
  rw [← h]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [← hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n) (s := A)
    ((not_congr hω).2 hxA)]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, hittingAfter_coord_succ _ 0, Nat.cast_succ,
    WithTop.add_right_inj WithTop.one_ne_top, shift_apply]

/-- **Hitting after time one, for functionals of the hitting time.** The first entrance time of
`A` after time one is one more than the first entrance time of `A` by the path seen from time one,
including the value `⊤`. So for the chain started at `x`, the mean of any function `F` of the first
entrance time of `A` after time one is the mean of `F (τ_A + 1)` for the chain started at the first
step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_one (hA : MeasurableSet A) (x : α)
    (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 1) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  have hF : Measurable fun ω : ℕ → α => F (Function.hittingAfter ω A 0 + 1) :=
    (measurable_of_countable fun t : WithTop ℕ => F (t + 1)).comp
      (measurable_hittingAfter_coord hA 0)
  simp_rw [hittingAfter_coord_succ A 0]
  rw [← Function.iterate_one (shift α), lintegral_markovChainLaw_dirac_comp_shift_iterate κ 1 hF,
    pow_one]

/-- **First-step analysis for functionals of a hitting time.** Started at a state `x ∉ A`, the
chain enters `A` at the same time as it does after time one. So the mean of any function `F` of
the first entrance time of `A` from `x` is the mean of `F (τ_A + 1)` for the chain started at the
first step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (hA : MeasurableSet A) {x : α}
    (hxA : x ∉ A) (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 0) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  rw [← lintegral_markovChainLaw_dirac_hittingAfter_one hA x F]
  refine lintegral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → α) ↦ ω n) ((not_congr hω).2 hxA)]

/-- **First-step analysis of the law of a hitting time.** For a state `x ∉ A`, the probability that
the chain started at `x` enters `A` by time `m + 1` is the probability of entering `A` by time `m`,
averaged over the first step. -/
theorem markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem (hA : MeasurableSet A) {x : α}
    (hxA : x ∉ A) (m : ℕ) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≤ m + 1} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ {ω | Function.hittingAfter ω A 0 ≤ m} ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hxA
    ((Set.Iic (m + 1 : WithTop ℕ)).indicator fun _ ↦ 1)
  have hF (t : WithTop ℕ) : (Set.Iic (m + 1 : WithTop ℕ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (t + 1) =
      (Set.Iic (m : WithTop ℕ)).indicator (fun _ ↦ 1) t := by
    simp only [Set.indicator_apply, Set.mem_Iic, WithTop.add_le_add_iff_right WithTop.one_ne_top]
  simpa only [hF, lintegral_indicator_const_comp (measurable_hittingAfter_coord hA 0)
    measurableSet_Iic, one_mul, Set.preimage, Set.mem_Iic] using h

/-- **Hitting probabilities are dominated by supersolutions.** Let `h : α → ℝ≥0∞` be at least `1`
on `A` and satisfy `∫⁻ y, h y ∂κ x ≤ h x` at every state `x ∉ A`. Then the chain started at `x`
ever enters `A` with probability at most `h x`. -/
theorem markovChainLaw_dirac_hittingAfter_ne_top_le (hA : MeasurableSet A) {h : α → ℝ≥0∞}
    (h1 : ∀ a ∈ A, 1 ≤ h a) (hh : ∀ x ∉ A, ∫⁻ y, h y ∂κ x ≤ h x) (x : α) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≠ ⊤} ≤ h x := by
  have hmem {x : α} (hx : x ∈ A) (E : Set (ℕ → α)) :
      markovChainLaw (Measure.dirac x) κ E ≤ h x := prob_le_one.trans (h1 x hx)
  have hle (m : ℕ) (x : α) :
      markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≤ m} ≤ h x := by
    induction m generalizing x with
    | zero =>
      by_cases hx : x ∈ A
      · exact hmem hx _
      · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
        filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω hle
        obtain ⟨j, hj, hjA⟩ := Function.hittingAfter_le_iff.1 hle
        obtain rfl : j = 0 := by simpa using hj
        exact hx (hω.1 hjA)
    | succ m ih =>
      by_cases hx : x ∈ A
      · exact hmem hx _
      · rw [Nat.cast_succ, markovChainLaw_dirac_hittingAfter_le_add_one_of_notMem hA hx]
        exact (lintegral_mono fun y => ih y).trans (hh x hx)
  have hUnion : {ω : ℕ → α | Function.hittingAfter ω A 0 ≠ ⊤} =
      ⋃ m : ℕ, {ω | Function.hittingAfter ω A 0 ≤ m} := by
    simpa only [lt_top_iff_ne_top, Nat.cast_withTop] using
      (WithTop.iUnion_setOf_le_coe fun ω : ℕ → α => Function.hittingAfter ω A 0).symm
  have hmono : Monotone fun m : ℕ => {ω : ℕ → α | Function.hittingAfter ω A 0 ≤ m} :=
    fun m k hmk => Set.ofPred_subset_ofPred.2 fun ω hω => hω.trans (Nat.cast_le.2 hmk)
  rw [hUnion, hmono.measure_iUnion]
  exact iSup_le fun m => hle m x

variable [MeasurableSingletonClass α]

/-- Started in `A` outside `B`, the chain enters `A` strictly before `B` with probability one: it
enters `A` at time zero and `B` only later, if at all. -/
theorem markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (hxA : x ∈ A)
    (hxB : x ∉ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} = 1 := by
  rw [← measure_univ (μ := markovChainLaw (Measure.dirac x) κ)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
  refine iff_of_true ((Function.hittingAfter_le_of_mem le_rfl (show ω 0 ∈ A by rwa [hω])).trans_lt
    (lt_of_not_ge fun h => ?_)) (Set.mem_univ ω)
  obtain ⟨j, hj, hjB⟩ := Function.hittingAfter_le_iff.1 h
  obtain rfl : j = 0 := by simpa using hj
  exact hxB (hω ▸ hjB)

/-- Started in `B`, the chain never enters `A` strictly before `B`, since it enters `B` at time
zero. -/
theorem markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem (hxB : x ∈ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 < Function.hittingAfter ω B 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
  rw [not_lt]
  exact (Function.hittingAfter_le_of_mem le_rfl (by rwa [hω])).trans zero_le

/-- The chain started at `x` enters `A` at time zero and at a point of `B` with probability one if
`x ∈ A ∩ B`, and with probability zero otherwise. -/
theorem markovChainLaw_dirac_hittingAfter_eq_zero_and_mem (x : α) (A B : Set α) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 = 0 ∧ ω 0 ∈ B} =
      (A ∩ B).indicator 1 x := by
  classical
  have h : {ω : ℕ → α | Function.hittingAfter ω A 0 = 0 ∧ ω 0 ∈ B} =ᵐ[
      markovChainLaw (Measure.dirac x) κ] if x ∈ A ∩ B then Set.univ else ∅ := by
    refine Filter.Eventually.set_eq ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
    have h0 : Function.hittingAfter ω A 0 = 0 ↔ ω 0 ∈ A := by
      simpa using Function.hittingAfter_eq_natCast_iff (f := ω) (A := A) (m := 0) (n := 0)
    rw [Set.mem_ofPred_eq, h0, hω]
    split_ifs with hx
    · exact iff_of_true hx (Set.mem_univ ω)
    · exact iff_of_false hx (Set.notMem_empty ω)
  rw [measure_congr h, Set.indicator_apply]
  split_ifs <;> simp

/-- Started in `A`, the chain first enters `A` at time `m + 1` and at a point of `B` with
probability zero, since it is in `A` at time zero. -/
theorem markovChainLaw_dirac_hittingAfter_eq_add_one_and_mem_of_mem (hxA : x ∈ A) (B : Set α)
    (m : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 = (m + 1 : ℕ) ∧ ω (m + 1) ∈ B} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω h
  exact (Function.hittingAfter_eq_natCast_iff.1 h.1).2.2 0 (by simp) (by rwa [hω])

end TauCeti.Probability
