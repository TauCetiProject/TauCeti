/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
public import TauCeti.Probability.Kernel.Composition.KernelLemmas
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.StateAction
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# The path law of a hidden Markov model

For a hidden Markov model `M : HMM S Y` on a countable discrete state space, the pairs of states
and observations form a homogeneous Markov chain on `S × Y`. From the pair `(s, y)` the next state
`s'` is drawn from the transition law `M.trans s`, and then its observation from the emission law
of `s'`, the measure with density `M.dens s'` with respect to `M.ref`; the old observation `y` is
not used. The **path law** `M.jointLaw` is the law of this chain on the path space `ℕ → S × Y`,
started from the initial state drawn from `M.init` and its observation drawn from its emission law.

This file constructs the transition kernel `M.transKernel` of the hidden states, the emission kernel
`M.emitKernel`, the kernel `M.pairKernel` of the pair chain and the path law, and proves the
conditional laws on which the probabilistic reading of filtering and smoothing rests:

* at time `0`, the state has law `M.init` and the observation has the emission law of that state
  (`jointLaw_map_eval_zero`);
* given the pairs up to time `n`, the state at time `n + 1` has law `M.trans` of the state at time
  `n` (`jointLaw_map_prefix_state_succ`), and given in addition the state at time `n + 1`, the
  observation at time `n + 1` has the emission law of that state (`jointLaw_map_prefix_obs_succ`);
* the hidden states alone form the Markov chain with initial law `M.init` and transition kernel
  `M.transKernel` (`jointLaw_map_states`); in particular the state at time `n` has law
  `(M.transKernel ^ n) ∘ₘ M.init.toMeasure` (`jointLaw_map_state_eval`);
* given the states up to time `n`, the observation at time `n` has the emission law of the state at
  time `n`, once the earlier observations are integrated out (`jointLaw_map_states_obs`).

The two one-step statements and the last one also give conditional distributions in Mathlib's
sense (`condDistrib_state_succ_ae_eq`, `condDistrib_obs_succ_ae_eq`,
`condDistrib_obs_states_ae_eq`).

The pair chain is the chain of state-action pairs of
`TauCeti.Probability.MarkovChain.StateAction`, with the emission kernel choosing the action and a
transition law that ignores it; the statements about the hidden states and about the observation
given the states specialise `MeasureTheory.Measure.markovChainLaw_compProd_map_fst`,
`MeasureTheory.Measure.markovChainLaw_compProd_map_eval` and
`MeasureTheory.Measure.markovChainLaw_compProd_map_prefix`.

## Main definitions

* `TauCeti.HMM.transKernel`: the transition kernel of the hidden states.
* `TauCeti.HMM.emitKernel`: the emission kernel, the measures with densities `M.dens s`.
* `TauCeti.HMM.pairKernel`: the transition kernel of the chain of state-observation pairs.
* `TauCeti.HMM.jointLaw`: the path law of the state-observation process.

## Main statements

* `TauCeti.HMM.jointLaw_map_eval_zero`: the law of the pair at time `0`.
* `TauCeti.HMM.jointLaw_map_prefix_succ`: the Markov property of the pair chain.
* `TauCeti.HMM.jointLaw_map_states`: the hidden process is a Markov chain.
* `TauCeti.HMM.jointLaw_map_eval`: the law of the pair at time `n`.
* `TauCeti.HMM.jointLaw_map_states_obs`: the observation at time `n` given the states up to `n`.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008),
  Definition 1.6 and Lemma 1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

namespace HMM

variable {S Y : Type*} [MeasurableSpace Y] [MeasurableSpace S] [Countable S]
  [DiscreteMeasurableSpace S] (M : HMM S Y)

/-! ### The kernels -/

/-- The transition kernel of the hidden states of `M`: from `s`, the measure of `M.trans s`. -/
def transKernel : Kernel S S :=
  Kernel.ofPMF M.trans

/-- The emission kernel of `M`: from `s`, the measure with density `M.dens s` with respect to the
reference measure `M.ref`, a probability measure by `M.lintegral_dens`. -/
def emitKernel : Kernel S Y :=
  Kernel.ofFunOfCountable fun s ↦ M.ref.withDensity fun y ↦ (M.dens s y : ℝ≥0∞)

/-- The transition kernel of the chain of state-observation pairs of `M`: from `(s, y)` the next
state `s'` is drawn from `M.trans s`, and its observation from `M.emitKernel s'`. The old
observation `y` is not used (`pairKernel_apply`). -/
def pairKernel : Kernel (S × Y) (S × Y) :=
  Kernel.prodMkRight Y M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd

theorem transKernel_def : M.transKernel = Kernel.ofPMF M.trans :=
  (rfl)

theorem pairKernel_def :
    M.pairKernel =
      Kernel.prodMkRight Y M.transKernel ⊗ₖ M.emitKernel.comap Prod.snd measurable_snd :=
  (rfl)

theorem transKernel_apply (s : S) : M.transKernel s = (M.trans s).toMeasure :=
  Kernel.ofPMF_apply _ _

@[simp]
theorem transKernel_apply_singleton (s s' : S) : M.transKernel s {s'} = M.trans s s' :=
  Kernel.ofPMF_apply_singleton _ _ _

instance : IsMarkovKernel M.transKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

theorem emitKernel_apply (s : S) :
    M.emitKernel s = M.ref.withDensity fun y ↦ (M.dens s y : ℝ≥0∞) :=
  (rfl)

/-- The emission kernel gives a measurable set `A` the integral of the emission density over `A`. -/
theorem emitKernel_apply' (s : S) {A : Set Y} (hA : MeasurableSet A) :
    M.emitKernel s A = ∫⁻ y in A, (M.dens s y : ℝ≥0∞) ∂M.ref := by
  rw [emitKernel_apply, withDensity_apply _ hA]

instance : IsMarkovKernel M.emitKernel :=
  ⟨fun s ↦ ⟨by rw [M.emitKernel_apply' s MeasurableSet.univ, Measure.restrict_univ,
    M.lintegral_dens]⟩⟩

/-- From the pair `(s, y)`, the pair kernel draws the next state from `M.transKernel s` and its
observation from the emission kernel; it does not depend on `y`. -/
@[simp]
theorem pairKernel_apply (p : S × Y) : M.pairKernel p = M.transKernel p.1 ⊗ₘ M.emitKernel := by
  rw [pairKernel, Kernel.compProd_apply_eq_compProd_sectR, Kernel.prodMkRight_apply]
  refine congrArg _ (Kernel.ext fun s' ↦ ?_)
  rw [Kernel.sectR_apply, Kernel.comap_apply]

instance : IsMarkovKernel M.pairKernel := by
  unfold pairKernel
  infer_instance

/-- Precomposed with a map `f` into the pairs, the pair kernel draws the next state from
`M.transKernel` at the state of `f a`, and its observation from the emission kernel. -/
theorem pairKernel_comap {α : Type*} [MeasurableSpace α] (f : α → S × Y) (hf : Measurable f) :
    M.pairKernel.comap f hf =
      M.transKernel.comap (fun a ↦ (f a).1) hf.fst ⊗ₖ
        M.emitKernel.comap Prod.snd measurable_snd := by
  rw [pairKernel, Kernel.comap_compProd]
  -- Each factor is now a pullback of a pullback, which is the pullback along the composite map.
  congr 1

/-- The emission kernel of a model with emission mass functions `emit` is `Kernel.ofPMF emit`. -/
@[simp]
theorem emitKernel_ofPMF [DiscreteMeasurableSpace Y] (init : PMF S) (trans : S → PMF S)
    (emit : S → PMF Y) : (ofPMF init trans emit).emitKernel = Kernel.ofPMF emit := by
  ext1 s
  rw [emitKernel_apply, withDensity_ofPMF_dens, Kernel.ofPMF_apply]

/-- The emission kernel of a model with emission laws `emit` dominated by a σ-finite reference
measure is `emit`. -/
@[simp]
theorem emitKernel_ofMeasure (init : PMF S) (trans : S → PMF S) (ref : Measure Y)
    [SigmaFinite ref] (emit : S → Measure Y) [∀ s, IsProbabilityMeasure (emit s)]
    (hemit : ∀ s, emit s ≪ ref) (s : S) :
    (ofMeasure init trans ref emit hemit).emitKernel s = emit s := by
  rw [emitKernel_apply, ofMeasure_ref]
  exact withDensity_ofMeasure_dens init trans ref emit hemit s

/-! ### The path law -/

/-- The **path law** of the hidden Markov model `M`: the law on `ℕ → S × Y` of the Markov chain of
state-observation pairs with transition kernel `M.pairKernel`, started from the initial state drawn
from `M.init` and its observation drawn from its emission law. -/
def jointLaw : Measure (ℕ → S × Y) :=
  markovChainLaw (M.init.toMeasure ⊗ₘ M.emitKernel) M.pairKernel

theorem jointLaw_def :
    M.jointLaw = markovChainLaw (M.init.toMeasure ⊗ₘ M.emitKernel) M.pairKernel :=
  (rfl)

instance : IsProbabilityMeasure M.jointLaw := by
  unfold jointLaw
  infer_instance

/-- The pair at time `0` has law `M.init ⊗ₘ M.emitKernel`: the state at time `0` has law `M.init`,
and its observation has the emission law of that state. -/
@[simp]
theorem jointLaw_map_eval_zero :
    M.jointLaw.map (fun ω ↦ ω 0) = M.init.toMeasure ⊗ₘ M.emitKernel :=
  markovChainLaw_map_eval_zero _ _

/-- **The Markov property of the pair chain.** The joint law of the pairs up to time `n` and of the
pair at time `n + 1` is the law of the pairs up to time `n` extended by `M.pairKernel` at the pair
of time `n`. -/
theorem jointLaw_map_prefix_succ (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), ω (n + 1))) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ ω i) ⊗ₘ
        M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
          (measurable_pi_apply _) :=
  markovChainLaw_map_prefix_succ_eq_compProd _ _ n

/-- Given the pairs up to time `n`, the state at time `n + 1` has law `M.trans` of the state at time
`n`: the joint law of the pairs up to time `n` and of the state at time `n + 1` is the law of the
pairs extended by `M.transKernel` at the state of time `n`. -/
theorem jointLaw_map_prefix_state_succ (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), (ω (n + 1)).1)) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ ω i) ⊗ₘ
        M.transKernel.comap (fun w : Fin (n + 1) → S × Y ↦ (w (Fin.last n)).1)
          (measurable_pi_apply _).fst := by
  rw [← Kernel.fst_compProd (M.transKernel.comap _ (measurable_pi_apply _).fst)
      (M.emitKernel.comap Prod.snd measurable_snd), ← M.pairKernel_comap _ (measurable_pi_apply _),
    Kernel.fst_eq,
    Measure.compProd_map measurable_fst, ← jointLaw_map_prefix_succ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- Given the pairs up to time `n` and the state at time `n + 1`, the observation at time `n + 1`
has the emission law of the state at time `n + 1`. -/
theorem jointLaw_map_prefix_obs_succ (n : ℕ) :
    M.jointLaw.map (fun ω ↦ (((fun i : Fin (n + 1) ↦ ω i), (ω (n + 1)).1), (ω (n + 1)).2)) =
      (M.jointLaw.map fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), (ω (n + 1)).1)) ⊗ₘ
        M.emitKernel.comap Prod.snd measurable_snd := by
  rw [jointLaw_map_prefix_state_succ, ← Measure.compProd_assoc,
    ← M.pairKernel_comap _ (measurable_pi_apply _),
    ← jointLaw_map_prefix_succ, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, MeasurableEquiv.prodAssoc]

/-- **The hidden states form a Markov chain.** Under the path law, the hidden process
`n ↦ (ω n).1` is the Markov chain with initial law `M.init` and transition kernel
`M.transKernel`. -/
@[simp]
theorem jointLaw_map_states :
    M.jointLaw.map (fun ω n ↦ (ω n).1) = markovChainLaw M.init.toMeasure M.transKernel :=
  (Measure.markovChainLaw_compProd_map_fst M.init.toMeasure (Kernel.prodMkRight Y M.transKernel)
    M.emitKernel).trans (by simp)

/-- The state at time `n` has law `M.init` moved `n` steps by the transition kernel. -/
theorem jointLaw_map_state_eval (n : ℕ) :
    M.jointLaw.map (fun ω ↦ (ω n).1) = (M.transKernel ^ n) ∘ₘ M.init.toMeasure := by
  rw [← Measure.markovChainLaw_map_eval, ← jointLaw_map_states,
    Measure.map_map (measurable_pi_apply n) (by fun_prop)]
  rfl

/-- The pair at time `n` has law `((M.transKernel ^ n) ∘ₘ M.init) ⊗ₘ M.emitKernel`: the state at
time `n` has the law of `jointLaw_map_state_eval`, and its observation has the emission law of that
state. -/
theorem jointLaw_map_eval (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ω n) = ((M.transKernel ^ n) ∘ₘ M.init.toMeasure) ⊗ₘ M.emitKernel :=
  (Measure.markovChainLaw_compProd_map_eval M.init.toMeasure (Kernel.prodMkRight Y M.transKernel)
    M.emitKernel n).trans (by simp)

/-- Given the states up to time `n`, the observation at time `n` has the emission law of the state
at time `n`: the joint law of the states up to time `n` and of the observation at time `n` is the
law of the states extended by `M.emitKernel` at the state of time `n`. -/
theorem jointLaw_map_states_obs (n : ℕ) :
    M.jointLaw.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i).1), (ω n).2)) =
      (M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1) ⊗ₘ
        M.emitKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (measurable_pi_apply _) :=
  Measure.markovChainLaw_compProd_map_prefix _ _ _ n

/-! ### Conditional distributions -/

/-- The conditional distribution of the state at time `n + 1` given the pairs up to time `n` is
`M.trans` of the state at time `n`. -/
theorem condDistrib_state_succ_ae_eq [Nonempty S] (n : ℕ) :
    condDistrib (fun ω ↦ (ω (n + 1)).1) (fun ω (i : Fin (n + 1)) ↦ ω i) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ ω i]
        M.transKernel.comap (fun w : Fin (n + 1) → S × Y ↦ (w (Fin.last n)).1)
          (measurable_pi_apply _).fst :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply _).fst.aemeasurable (M.jointLaw_map_prefix_state_succ n)

/-- The conditional distribution of the observation at time `n + 1` given the pairs up to time `n`
and the state at time `n + 1` is the emission law of the state at time `n + 1`. -/
theorem condDistrib_obs_succ_ae_eq [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (fun ω ↦ (ω (n + 1)).2) (fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), (ω (n + 1)).1))
        M.jointLaw
      =ᵐ[M.jointLaw.map fun ω ↦ ((fun i : Fin (n + 1) ↦ ω i), (ω (n + 1)).1)]
        (M.emitKernel.comap Prod.snd measurable_snd : Kernel ((Fin (n + 1) → S × Y) × S) Y) :=
  condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop)
    (measurable_pi_apply _).snd.aemeasurable
    (M.jointLaw_map_prefix_obs_succ n)

/-- The conditional distribution of the observation at time `n` given the states up to time `n` is
the emission law of the state at time `n`. -/
theorem condDistrib_obs_states_ae_eq [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (fun ω ↦ (ω n).2) (fun ω (i : Fin (n + 1)) ↦ (ω i).1) M.jointLaw
      =ᵐ[M.jointLaw.map fun ω (i : Fin (n + 1)) ↦ (ω i).1]
        M.emitKernel.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (measurable_pi_apply _) :=
  condDistrib_ae_eq_of_measure_eq_compProd
    (Measurable.aemeasurable (by fun_prop))
    (measurable_pi_apply _).snd.aemeasurable (M.jointLaw_map_states_obs n)

end HMM

end TauCeti
