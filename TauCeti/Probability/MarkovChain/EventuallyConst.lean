/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Probability.MarkovChain.Cylinder

/-!
# Markov chains that stop moving

Let `B` be a set of states of a homogeneous Markov chain such that from every state of `B` the next
state lies in `B` with probability at most `q < 1`. Then almost every path is outside `B` at
infinitely many times, because the chain stays in `B` for `n` further steps with probability at most
`q ^ n`.

In particular a chain that stays at a state `a` with probability less than one cannot rest there
forever. On a countable state space it follows that almost every path that is eventually constant
ends at an absorbing state, one with `κ a {a} = 1`. For a chain with values in `ℕ` or `ℤ`, being
eventually constant is the same as convergence to a finite limit, so almost every convergent path of
such a chain has an absorbing state as its limit. In particular, a chain without absorbing states
almost surely does not converge to a finite limit.

The initial measure can be arbitrary.

## Main results

* `ProbabilityTheory.Kernel.markovChainLaw_setOf_forall_lt_succ_mem_le`: a chain that stays in `B`
  with probability at most `q` from every state of `B` spends the times `0, …, n` in `B` with mass
  at most `ν B * q ^ n`, where `ν` is the initial measure;
  `ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_forall_lt_succ_mem_le` is the bound for the
  chain started at a point.
* `ProbabilityTheory.Kernel.ae_frequently_notMem`: almost every path is infinitely often outside a
  set that the chain leaves with a probability bounded below.
* `ProbabilityTheory.Kernel.ae_frequently_ne`: if `κ a {a} ≠ 1`, almost every path is different from
  `a` infinitely often.
* `ProbabilityTheory.Kernel.ae_forall_apply_singleton_eq_one_of_eventually_eq`: on a countable state
  space, almost every path that is eventually equal to some state `a` has `κ a {a} = 1`.
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- If the chain stays in `B` with probability at most `q` from every state of `B`, then it spends
the times `0, …, n` in `B` with probability at most `q ^ n`, and with probability zero if it starts
outside `B`. -/
theorem markovChainLaw_dirac_setOf_forall_lt_succ_mem_le (κ : Kernel S S) [IsMarkovKernel κ]
    {B : Set S} (hB : MeasurableSet B) {q : ℝ≥0∞} (h : ∀ x ∈ B, κ x B ≤ q) (n : ℕ) (x : S) :
    markovChainLaw (Measure.dirac x) κ {w | ∀ i < n + 1, w i ∈ B} ≤
      B.indicator (fun _ ↦ q ^ n) x := by
  induction n generalizing x with
  | zero =>
    rw [markovChainLaw_dirac_setOf_forall_lt_succ_apply_mem κ (B := fun _ ↦ B) (fun _ ↦ hB)]
    by_cases hx : x ∈ B <;> simp [hx]
  | succ n ih =>
    rw [markovChainLaw_dirac_setOf_forall_lt_succ_apply_mem κ (B := fun _ ↦ B) (fun _ ↦ hB)]
    by_cases hx : x ∈ B
    · simp only [hx, Set.indicator_of_mem, Pi.one_apply, one_mul]
      calc ∫⁻ y, markovChainLaw (Measure.dirac y) κ {w | ∀ i < n + 1, w i ∈ B} ∂κ x
          ≤ ∫⁻ y, B.indicator (fun _ ↦ q ^ n) y ∂κ x := lintegral_mono ih
        _ = q ^ n * κ x B := lintegral_indicator_const hB _
        _ ≤ q ^ (n + 1) := by rw [pow_succ]; gcongr; exact h x hx
    · simp [hx]

/-- **Geometric bound for staying in a set.** If the chain stays in `B` with probability at most `q`
from every state of `B`, then from every initial measure `ν` the mass of the paths that are in `B`
at all the times `0, …, n` is at most `ν B * q ^ n`. No finiteness or normalization of `ν` is
required. -/
theorem markovChainLaw_setOf_forall_lt_succ_mem_le (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) {B : Set S} (hB : MeasurableSet B) {q : ℝ≥0∞} (h : ∀ x ∈ B, κ x B ≤ q)
    (n : ℕ) : markovChainLaw ν κ {w | ∀ i < n + 1, w i ∈ B} ≤ ν B * q ^ n := by
  have hE : MeasurableSet {w : ℕ → S | ∀ i < n + 1, w i ∈ B} := by measurability
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.aemeasurable _)]
  calc ∫⁻ x, κ.markovChainKernel x {w | ∀ i < n + 1, w i ∈ B} ∂ν
      ≤ ∫⁻ x, B.indicator (fun _ ↦ q ^ n) x ∂ν := lintegral_mono fun x ↦ by
        simpa only [markovChainKernel_apply] using
          κ.markovChainLaw_dirac_setOf_forall_lt_succ_mem_le hB h n x
    _ = ν B * q ^ n := by rw [lintegral_indicator_const hB, mul_comm]

/-- **A Markov chain does not stay forever in a set that it leaves with probability bounded below.**
If from every state of `B` the next state lies in `B` with probability at most `q < 1`, then almost
surely the chain is outside `B` at infinitely many times. No finiteness or normalization of the
initial measure is required. -/
theorem ae_frequently_notMem (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) {B : Set S}
    (hB : MeasurableSet B) {q : ℝ≥0∞} (hq : q < 1) (h : ∀ x ∈ B, κ x B ≤ q) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∃ᶠ n in atTop, w n ∉ B := by
  have hmeas : MeasurableSet {w : ℕ → S | ∃ᶠ n in atTop, w n ∉ B} := by
    simp only [frequently_atTop]
    measurability
  have hE : MeasurableSet {w : ℕ → S | ∀ i, w i ∈ B} := by measurability
  have hzero (y : S) : markovChainLaw (Measure.dirac y) κ {w | ∀ i, w i ∈ B} = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      fun n ↦ ?_) bot_le
    calc markovChainLaw (Measure.dirac y) κ {w | ∀ i, w i ∈ B}
        ≤ markovChainLaw (Measure.dirac y) κ {w | ∀ i < n + 1, w i ∈ B} :=
          measure_mono fun w hw i _ ↦ hw i
      _ ≤ B.indicator (fun _ ↦ q ^ n) y :=
          κ.markovChainLaw_dirac_setOf_forall_lt_succ_mem_le hB h n y
      _ ≤ q ^ n := Set.indicator_le_self' (fun _ _ ↦ bot_le) y
  -- The path seen from time `n` is a chain again, so it stays in `B` with probability zero.
  have hdirac (x : S) : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ, ∃ᶠ n in atTop, w n ∉ B := by
    simp only [frequently_atTop]
    refine ae_all_iff.2 fun n ↦ ?_
    have hn := markovChainLaw_dirac_preimage_shift_iterate κ n hE x
    simp only [hzero, lintegral_zero] at hn
    refine measure_mono_null ?_ hn
    intro w hw i
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hw
    rw [shift_iterate_apply]
    exact hw _ (Nat.le_add_left n i)
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae hmeas
    (ae_of_all _ fun x ↦ by simpa only [markovChainKernel_apply] using hdirac x)

/-- If a homogeneous Markov chain stays at the state `a` with probability less than one, then almost
surely it is different from `a` at infinitely many times. No finiteness or normalization of the
initial measure is required, and `{a}` need not be measurable. -/
theorem ae_frequently_ne (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) {a : S}
    (ha : κ a {a} ≠ 1) : ∀ᵐ w ∂markovChainLaw ν κ, ∃ᶠ n in atTop, w n ≠ a := by
  -- Among the states of a measurable hull of `{a}`, keep those that are as likely to leave it.
  let T := toMeasurable (κ a) {a}
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hB : MeasurableSet (T ∩ {x | κ x T ≤ κ a {a}}) :=
    hT.inter (measurableSet_le (κ.measurable_coe hT) measurable_const)
  have haB : a ∈ T ∩ {x | κ x T ≤ κ a {a}} :=
    ⟨subset_toMeasurable _ _ rfl, (measure_toMeasurable _).le⟩
  filter_upwards [κ.ae_frequently_notMem ν hB (prob_le_one.lt_of_ne ha)
    fun x hx ↦ (measure_mono Set.inter_subset_left).trans hx.2] with w hw
  exact hw.mono fun n hn hna ↦ hn (hna ▸ haB)

/-- On a countable state space, a homogeneous Markov chain can only come to rest at an absorbing
state: almost every path that is eventually equal to a state `a` has `κ a {a} = 1`. No finiteness or
normalization of the initial measure is required. -/
theorem ae_forall_apply_singleton_eq_one_of_eventually_eq [Countable S] (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ a, (∀ᶠ n in atTop, w n = a) → κ a {a} = 1 := by
  refine ae_all_iff.2 fun a ↦ ?_
  by_cases ha : κ a {a} = 1
  · exact ae_of_all _ fun _ _ ↦ ha
  · filter_upwards [κ.ae_frequently_ne ν ha] with w hw h
    exact (hw (h.mono fun _ hn ↦ not_not.2 hn)).elim

end ProbabilityTheory.Kernel
