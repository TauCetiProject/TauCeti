/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.Reachability

/-!
# Reachability along Markov-chain paths

On a countable state space, almost every path of a Markov chain moves only along
positive-mass transitions. Consequently every later state is reachable from every earlier
state, simultaneously for all pairs of times. This connects the kernel's reachability
relation to pathwise arguments about closed sets and communicating classes.

In particular a path that has reached an absorbing state stays there, so the probabilities of
being at that state at time `n` increase to the probability of ever reaching it. Started at an
absorbing state, the path law is the point mass at the constant path; this holds on every
measurable state space.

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

omit [Countable S] [MeasurableSingletonClass S] in
/-- Started at an absorbing state, the chain stays there: if one step of `κ` keeps the state `a`
fixed, the path law from `a` is the point mass at the constant path. Neither countability nor
measurable singletons are needed. -/
@[simp]
theorem markovChainLaw_dirac_of_apply_eq_dirac {κ : Kernel S S} [IsMarkovKernel κ] {a : S}
    (ha : κ a = Measure.dirac a) :
    markovChainLaw (Measure.dirac a) κ = Measure.dirac (fun _ => a) := by
  symm
  refine Measure.eq_markovChainLaw (Measure.dirac a) κ
    (Measure.map_dirac' (measurable_pi_apply 0) _) fun n => ?_
  rw [Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    Kernel.comap_apply, ha, Measure.dirac_apply' _ (measurable_prodMk_left hs),
    Measure.dirac_apply' _ hs]
  -- The constant `1` composed with `Prod.mk` is `1` by definition (`Pi.one_comp`).
  exact (Set.indicator_comp_right _ (g := 1)).symm

/-- If one step of `κ` keeps the state `a` fixed, the probabilities of being at `a` at time `n`
increase to the probability of ever reaching `a`. -/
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

/-- Reachability along all pairs of observation times holds in every realization of a
countable-state chain, not just on the canonical path space. -/
theorem ae_forall_reaches
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) :
    ∀ᵐ ω ∂μ, ∀ m n, m ≤ n → κ.Reaches (X m ω) (X n ω) := by
  exact (h.ae_iff (measurableSet_setOfPred.1 (κ.measurableSet_forall_reaches))).2
    (κ.ae_forall_reaches ν)

end ProbabilityTheory.HasLaw
