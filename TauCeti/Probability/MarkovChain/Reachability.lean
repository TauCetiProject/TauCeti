/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Markov.Chain
public import TauCeti.Probability.Kernel.Reachability

/-!
# Reachability along Markov-chain paths

On a countable state space, almost every path of a Markov chain moves only along
positive-mass transitions. Consequently every later state is reachable from every earlier
state, simultaneously for all pairs of times. This connects the kernel's reachability
relation to pathwise arguments about closed sets and communicating classes.

In particular almost every path that has reached an absorbing state stays there, so the measures
of the events of being at that state at time `n` converge to the measure of the event of ever
reaching it.

The initial measure can be arbitrary. The assertion also transfers to any realization
with the same path law.

In particular the sums along almost every path of a coboundary along the transitions,
`h y = u y - u z` whenever `κ y {z} > 0`, telescope: `∑_{k < n} h (X_k) = u (X_0) - u (X_n)`
(`ProbabilityTheory.Kernel.ae_forall_sum_range_eq_sub`).

On any state space with measurable singletons, countable or not, the chain started at `x` almost
surely never visits `y` exactly when `x` does not reach `y`
(`ProbabilityTheory.Kernel.ae_forall_ne_iff_not_reaches`).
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

private theorem measurableSet_forall_apply_singleton_ne_zero (κ : Kernel S S) :
    MeasurableSet {w : ℕ → S | ∀ n, κ (w n) {w (n + 1)} ≠ 0} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun n => (Set.to_countable {p : S × S | κ p.1 {p.2} ≠ 0}).measurableSet
    |>.preimage (by fun_prop : Measurable fun w : ℕ → S => (w n, w (n + 1)))

/-- Almost every chain path moves only along positive-mass transitions: at every time `n`, the
transition from the state at time `n` to the state at time `n + 1` has positive mass.
No finiteness or normalization of the initial measure is required. -/
theorem ae_forall_apply_singleton_ne_zero (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ n, κ (w n) {w (n + 1)} ≠ 0 := by
  have hp : MeasurableSet {p : S × S | κ p.1 {p.2} ≠ 0} := (Set.to_countable _).measurableSet
  have hdirac (x : S) : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ n, κ (w n) {w (n + 1)} ≠ 0 := by
    refine ae_all_iff.2 fun n => ?_
    apply (ae_map_iff (μ := markovChainLaw (Measure.dirac x) κ)
      (p := fun p : S × S => κ p.1 {p.2} ≠ 0)
      (f := fun w : ℕ → S => (w n, w (n + 1))) (by fun_prop) hp).1
    rw [markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hp]
    exact ae_of_all _ fun y => ae_iff_of_countable.2 fun z hz => hz
  rw [Measure.markovChainLaw_eq_comp]
  exact Measure.ae_comp_of_ae_ae (κ.measurableSet_forall_apply_singleton_ne_zero)
    (ae_of_all _ fun x => by simpa only [markovChainKernel_apply] using hdirac x)

/-- Almost every chain path respects reachability between all ordered pairs of times.
No finiteness or normalization of the initial measure is required. -/
theorem ae_forall_reaches (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → κ.Reaches (w m) (w n) := by
  filter_upwards [κ.ae_forall_apply_singleton_ne_zero ν] with w hw m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact Reaches.refl _
  | succ n _ ih => exact ih.trans (reaches_of_pos (pos_iff_ne_zero.2 (hw n)))

/-- If `h y = u y - u z` along every transition `y → z` of positive mass, then almost every chain
path has `∑_{k < n} h (X_k) = u (X_0) - u (X_n)` for every `n`: the sums of `h` along the path
telescope. No finiteness or normalization of the initial measure is required. -/
theorem ae_forall_sum_range_eq_sub {G : Type*} [AddCommGroup G] (κ : Kernel S S) [IsMarkovKernel κ]
    {h u : S → G} (hu : ∀ y z, 0 < κ y {z} → h y = u y - u z) (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ n, ∑ k ∈ Finset.range n, h (w k) = u (w 0) - u (w n) := by
  filter_upwards [κ.ae_forall_apply_singleton_ne_zero ν] with w hw n
  rw [← Finset.sum_range_sub' (fun k => u (w k))]
  exact Finset.sum_congr rfl fun k _ => hu _ _ (pos_iff_ne_zero.2 (hw k))

omit [Countable S] in
/-- The chain started at `x` almost surely never visits `y` exactly when `x` does not reach `y`. -/
theorem ae_forall_ne_iff_not_reaches {κ : Kernel S S} [IsMarkovKernel κ] {x y : S} :
    (∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ∀ n, ω n ≠ y) ↔ ¬ κ.Reaches x y := by
  rw [ae_all_iff, reaches_def, not_exists]
  refine forall_congr' fun n => ?_
  rw [ae_iff, ← Measure.dirac_bind (κ ^ n).measurable x,
    ← Measure.markovChainLaw_setOf_apply_eq_comp]
  simp

/-- Absorption is permanent: if one step of `κ` keeps the state `a` fixed, almost every chain path
that is at `a` at some time stays at `a` at every later time. -/
theorem ae_markovChainLaw_eq_of_le {κ : Kernel S S} [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) (ν : Measure S) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ m n, m ≤ n → w m = a → w n = a := by
  filter_upwards [κ.ae_forall_reaches ν] with w hw m n hmn hm
  obtain ⟨k, hk⟩ := (reaches_def _ _).1 (hw m n hmn)
  by_contra hne
  rw [hm, pow_apply_eq_dirac_of_apply_eq_dirac ha,
    Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem (Ne.symm hne)] at hk
  exact hk.false

/-- If one step of `κ` keeps the state `a` fixed, the measures of the events of being at `a` at
time `n` converge to the measure of the event of ever reaching `a`, for every initial measure. -/
theorem tendsto_markovChainLaw_setOf_eq_of_absorbing {κ : Kernel S S} [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) (ν : Measure S) :
    Tendsto (fun n => markovChainLaw ν κ {w | w n = a}) atTop
      (𝓝 (markovChainLaw ν κ {w | ∃ n, w n = a})) := by
  have hU : {w : ℕ → S | ∃ n, w n = a} = ⋃ n, {w | w n = a} := by ext; simp
  rw [hU]
  refine (tendsto_measure_iUnion_accumulate (μ := markovChainLaw ν κ)).congr fun n => ?_
  refine measure_congr ?_
  filter_upwards [ae_markovChainLaw_eq_of_le ha ν] with w hw
  simp only [mem_accumulate, mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hw0⟩ => hw k n hk hw0, fun h => ⟨n, le_rfl, h⟩⟩

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

variable {S Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] {κ : Kernel S S} [IsMarkovKernel κ]
  {ν : Measure S} {μ : Measure Ω} {X : ℕ → Ω → S}

/-- Every realization of a countable-state chain almost surely moves only along positive-mass
transitions, not just the canonical path. -/
theorem ae_forall_apply_singleton_ne_zero
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ, ∀ n, κ (X n ω) {X (n + 1) ω} ≠ 0 :=
  (h.ae_iff (measurableSet_setOfPred.1 (κ.measurableSet_forall_apply_singleton_ne_zero))).2
    (κ.ae_forall_apply_singleton_ne_zero ν)

/-- Reachability along all pairs of observation times holds in every realization of a
countable-state chain, not just on the canonical path space. -/
theorem ae_forall_reaches
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → κ.Reaches (X m ω) (X n ω) := by
  exact (h.ae_iff (measurableSet_setOfPred.1 (κ.measurableSet_forall_reaches))).2
    (κ.ae_forall_reaches ν)

end ProbabilityTheory.HasLaw
