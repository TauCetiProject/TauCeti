/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Reachability along Markov-chain paths

On a countable state space, almost every path of a Markov chain moves only along
positive-mass transitions. Consequently every later state is reachable from every earlier
state, simultaneously for all pairs of times. This connects the kernel's reachability
relation to pathwise arguments about closed sets and communicating classes.

Almost every path that has entered a measurable closed set stays there, so the measures of the
events of being in that set at time `n` converge to the measure of the event of ever entering it,
and almost every path enters it exactly when the path seen from any later time does. These
statements hold on every state space. For an absorbing state they are the case of a closed
singleton, and need measurable singletons.

The initial measure can be arbitrary. The assertion also transfers to any realization
with the same path law.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

private theorem measurableSet_forall_reaches (κ : Kernel S S) :
    MeasurableSet {w : ℕ → S | ∀ m n, m ≤ n → κ.Reaches (w m) (w n)} := by
  simp only [ofPred_forall]
  measurability

/-- Almost every chain path respects reachability between all ordered pairs of times.
No finiteness or normalization of the initial measure is required. -/
theorem ae_forall_reaches (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → κ.Reaches (w m) (w n) := by
  have hdirac (x : S) : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ m n, m ≤ n → κ.Reaches (w m) (w n) := by
    have hstep : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
        ∀ n, κ.Reaches (w n) (w (n + 1)) := by
      refine ae_all_iff.2 fun n => ?_
      have hp : MeasurableSet {p : S × S | κ.Reaches p.1 p.2} :=
        (Set.to_countable _).measurableSet
      apply (ae_map_iff (μ := markovChainLaw (Measure.dirac x) κ)
        (p := fun p : S × S => κ.Reaches p.1 p.2)
        (f := fun w : ℕ → S => (w n, w (n + 1))) (by fun_prop) hp).1
      rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
      exact ae_of_all _ fun y => ae_iff_of_countable.2 fun z hz =>
        reaches_of_pos (pos_iff_ne_zero.2 hz)
    filter_upwards [hstep] with w hw m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Reaches.refl _
    | succ n _ ih => exact ih.trans (hw n)
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae (κ.measurableSet_forall_reaches) (ae_of_all _ fun x => by
    simpa only [markovChainKernel_apply] using hdirac x)

section ClosedSet

variable {T : Type*} [MeasurableSpace T] {κ : Kernel T T} [IsMarkovKernel κ] {s : Set T}

/-- A closed set of states is never left: almost every chain path that is in a measurable closed
set `s` at some time is in `s` at every later time. -/
theorem IsClosedSet.ae_markovChainLaw_mem_of_le (hclosed : κ.IsClosedSet s) (hs : MeasurableSet s)
    (ν : Measure T) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → w m ∈ s → w n ∈ s := by
  have hset : MeasurableSet {w : ℕ → T | ∀ m n, m ≤ n → w m ∈ s → w n ∈ s} := by
    simp only [ofPred_forall]
    measurability
  have hdirac (x : T) : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ m n, m ≤ n → w m ∈ s → w n ∈ s := by
    -- a single step never leaves `s`
    have hstep : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ, ∀ n, w n ∈ s → w (n + 1) ∈ s := by
      refine ae_all_iff.2 fun n => ?_
      have hp : MeasurableSet {p : T × T | p.1 ∈ s → p.2 ∈ s} := by measurability
      apply (ae_map_iff (μ := markovChainLaw (Measure.dirac x) κ)
        (p := fun p : T × T => p.1 ∈ s → p.2 ∈ s)
        (f := fun w : ℕ → T => (w n, w (n + 1))) (by fun_prop) hp).1
      rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ s
      · filter_upwards [ae_iff.2 ((isClosedSet_def κ s).1 hclosed y hy)] with z hz _ using hz
      · exact ae_of_all _ fun z h => absurd h hy
    filter_upwards [hstep] with w hw m n hmn hm
    induction n, hmn using Nat.le_induction with
    | base => exact hm
    | succ n _ ih => exact hw n ih
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae hset (ae_of_all _ fun x => by
    simpa only [markovChainKernel_apply] using hdirac x)

/-- Almost every chain path enters a measurable closed set `s` exactly when the path seen from time
`n` does. -/
theorem IsClosedSet.setOf_exists_mem_ae_eq_preimage_shift_iterate (hclosed : κ.IsClosedSet s)
    (hs : MeasurableSet s) (ν : Measure T) (n : ℕ) :
    {w : ℕ → T | ∃ m, w m ∈ s} =ᵐ[markovChainLaw ν κ] (shift T)^[n] ⁻¹' {w | ∃ m, w m ∈ s} := by
  filter_upwards [hclosed.ae_markovChainLaw_mem_of_le hs ν] with w hw
  simp only [preimage_ofPred_eq, shift_iterate_apply]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, hw m (m + n) (by omega) hm⟩, fun ⟨m, hm⟩ => ⟨m + n, hm⟩⟩

/-- The measures of the events of being in a measurable closed set `s` at time `n` converge to the
measure of the event of ever entering `s`, for every initial measure. -/
theorem IsClosedSet.tendsto_markovChainLaw_setOf_mem (hclosed : κ.IsClosedSet s)
    (hs : MeasurableSet s) (ν : Measure T) :
    Tendsto (fun n => markovChainLaw ν κ {w | w n ∈ s}) atTop
      (𝓝 (markovChainLaw ν κ {w | ∃ n, w n ∈ s})) := by
  have hU : {w : ℕ → T | ∃ n, w n ∈ s} = ⋃ n, {w | w n ∈ s} := by ext; simp
  rw [hU]
  refine (tendsto_measure_iUnion_accumulate (μ := markovChainLaw ν κ)).congr fun n => ?_
  refine measure_congr ?_
  filter_upwards [hclosed.ae_markovChainLaw_mem_of_le hs ν] with w hw
  simp only [mem_accumulate, mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hw0⟩ => hw k n hk hw0, fun h => ⟨n, le_rfl, h⟩⟩

end ClosedSet

omit [Countable S] in
/-- Absorption is permanent: if one step of `κ` keeps the state `a` fixed, almost every chain path
that is at `a` at some time stays at `a` at every later time. -/
theorem ae_markovChainLaw_eq_of_le {κ : Kernel S S} [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → w m = a → w n = a :=
  (isClosedSet_singleton_of_apply_eq_dirac ha).ae_markovChainLaw_mem_of_le
    (measurableSet_singleton a) ν

omit [Countable S] in
/-- If one step of `κ` keeps the state `a` fixed, almost every chain path reaches `a` exactly when
the path seen from time `n` does. -/
theorem setOf_exists_eq_ae_eq_preimage_shift_iterate (κ : Kernel S S) [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) (ν : Measure S) (n : ℕ) :
    {w : ℕ → S | ∃ m, w m = a} =ᵐ[markovChainLaw ν κ] (shift S)^[n] ⁻¹' {w | ∃ m, w m = a} :=
  (isClosedSet_singleton_of_apply_eq_dirac ha).setOf_exists_mem_ae_eq_preimage_shift_iterate
    (measurableSet_singleton a) ν n

omit [Countable S] in
/-- If one step of `κ` keeps the state `a` fixed, the measures of the events of being at `a` at
time `n` converge to the measure of the event of ever reaching `a`, for every initial measure. -/
theorem tendsto_markovChainLaw_setOf_eq_of_absorbing {κ : Kernel S S} [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) (ν : Measure S) :
    Tendsto (fun n => markovChainLaw ν κ {w | w n = a}) atTop
      (𝓝 (markovChainLaw ν κ {w | ∃ n, w n = a})) :=
  (isClosedSet_singleton_of_apply_eq_dirac ha).tendsto_markovChainLaw_setOf_mem
    (measurableSet_singleton a) ν

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

variable {S Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
  {ν : Measure S} {μ : Measure Ω} {X : ℕ → Ω → S}

/-- Reachability along all pairs of observation times holds in every realization of a
countable-state chain, not just on the canonical path space. -/
theorem ae_forall_reaches
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → κ.Reaches (X m ω) (X n ω) := by
  exact (h.ae_iff (measurableSet_setOfPred.1 (κ.measurableSet_forall_reaches))).2
    (κ.ae_forall_reaches ν)

end ProbabilityTheory.HasLaw
