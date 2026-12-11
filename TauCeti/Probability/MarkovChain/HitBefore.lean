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

/-!
# First-step analysis of hitting probabilities

For sets `A` and `B` of states, let `τ_A` and `τ_B` be the first entrance times of `A` and `B` by
the coordinate process on path space, counting time zero. The probability
`h x = ℙ_x(τ_A < τ_B)` that the chain started at `x` enters `A` strictly before it enters `B` is
the basic hitting probability of potential theory: on a finite state space it solves the discrete
Dirichlet problem with boundary values `1` on `A \ B` and `0` on `B`. This file proves the two
facts behind that description.

* **Boundary values.** `h x = 1` when `x ∈ A` and `x ∉ B`, and `h x = 0` when `x ∈ B`. An event
  `τ_A < τ_B` fails when both times are infinite.
* **First-step analysis.** Off `A ∪ B` the function `h` is harmonic for the chain:
  `h x = ∫ h dκ x`. Both entrance times of a path from `x ∉ A ∪ B` are one more than those of the
  path shifted by one step, including the value `⊤`, so the event is the shifted event, and the
  Markov property at time `1` averages `h` over the first step.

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
        {ω | hittingAfter (fun n ω => ω n) A 1 ω < hittingAfter (fun n ω => ω n) B 1 ω} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} ∂κ x := by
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
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 1 ω} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} ∂κ x := by
  rw [← markovChainLaw_dirac_hittingAfter_one_lt hA hB x]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [hittingAfter_succ_of_notMem (s := A) ((not_congr hω).2 hxA)]

/-- **First-step analysis of hitting probabilities.** For a state `x` outside `A` and `B`, the
probability that the chain started at `x` enters `A` strictly before `B` is the average of the
same probability over the first step: the hitting probability is harmonic for the chain off
`A ∪ B`. -/
theorem markovChainLaw_dirac_hittingAfter_lt_of_notMem (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hxA : x ∉ A) (hxB : x ∉ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} ∂κ x := by
  rw [← markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one hA hB hxA]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hB x] with ω hω
  rw [hittingAfter_succ_of_notMem (s := B) ((not_congr hω).2 hxB)]

variable [MeasurableSingletonClass α]

/-- Started in `A` outside `B`, the chain enters `A` strictly before `B` with probability one: it
enters `A` at time zero and `B` only later, if at all. -/
theorem markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (hxA : x ∈ A)
    (hxB : x ∉ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} = 1 := by
  rw [← measure_univ (μ := markovChainLaw (Measure.dirac x) κ)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
  refine iff_of_true ((hittingAfter_le_of_mem le_rfl (show ω 0 ∈ A by rwa [hω])).trans_lt
    (lt_of_not_ge fun h => ?_)) (Set.mem_univ ω)
  obtain ⟨j, hj, hjB⟩ := hittingAfter_le_iff.1 h
  obtain rfl : j = 0 := by simpa using hj
  exact hxB (hω ▸ hjB)

/-- Started in `B`, the chain never enters `A` strictly before `B`, since it enters `B` at time
zero. -/
theorem markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem (hxB : x ∈ B) :
    markovChainLaw (Measure.dirac x) κ
        {ω | hittingAfter (fun n ω => ω n) A 0 ω < hittingAfter (fun n ω => ω n) B 0 ω} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω
  rw [not_lt]
  exact (hittingAfter_le_of_mem le_rfl (by rwa [hω])).trans zero_le

end TauCeti.Probability
