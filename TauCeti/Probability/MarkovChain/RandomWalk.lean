/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.GroupWalk.Basic
public import TauCeti.Probability.MarkovChain.Simulation

/-!
# Additive random walks as Markov chains

For an s-finite increment law `μ`, `Measure.additiveWalk μ` (generated via `@[to_additive]` from
`Measure.multiplicativeWalk` in `TauCeti.Probability.MarkovChain.GroupWalk.Basic`) adds a fresh
increment with law `μ` to the current state.
Partial sums of independent increments with common law `μ` have the corresponding
Markov-chain path law, on any measurable sample space. No cancellation, topology,
or countability of the state space is needed.

This identifies the discrete skeleton of a counting process from its increment laws,
rather than merely identifying its separate one-time marginals.

See J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.1, for
random walks viewed as homogeneous Markov chains.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- A walk with natural-valued increments cannot decrease its state; its singleton
transition weights are shifted increment masses. -/
theorem additiveWalk_apply_singleton (μ : Measure ℕ) [SFinite μ] (i j : ℕ) :
    additiveWalk μ i {j} = if i ≤ j then μ {j - i} else 0 := by
  rw [additiveWalk_apply' _ _ (measurableSet_singleton _)]
  by_cases hij : i ≤ j
  · have hpre : (fun k : ℕ => i + k) ⁻¹' {j} = {j - i} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    simp [hpre, hij]
  · have hpre : (fun k : ℕ => i + k) ⁻¹' {j} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact iff_false_intro (fun h => hij (by omega))
    simp [hpre, hij]

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {α Ω : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]
  [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → α} {μ : Measure α}
  [IsProbabilityMeasure μ]

/-- Partial sums of independent increments with common law `μ`, starting at `a`, have
Markov-chain path law with initial law `δ_a` and transition kernel `μ.additiveWalk`. -/
theorem hasLaw_markovChainLaw_partialSums (hU : ∀ n, Measurable (U n))
    (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U n) μ P) (a : α) :
    HasLaw (fun ω n => a + ∑ j ∈ Finset.range n, U j ω)
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P := by
  have := hindep.isProbabilityMeasure
  let S (u : ℕ → α) (n : ℕ) := a + ∑ j ∈ Finset.range n, u j
  have hS : Measurable S := by fun_prop
  have hsim := hasLaw_randomizedChain (g := fun _ : α => a) (f := fun x u => x + u)
    measurable_const (by fun_prop) hU hindep hlaw (Measure.dirac a) μ.additiveWalk
    (by simp) (fun x => (Measure.additiveWalk_apply μ x).symm)
  have heq (u : ℕ → α) (n : ℕ) :
      randomizedChain (fun _ => a) (fun x v => x + v) u n = S (fun j => u (j + 1)) n := by
    induction n with
    | zero => simp [S]
    | succ n ih => simp [randomizedChain_succ, ih, S, Finset.sum_range_succ, add_assoc]
  have htail : HasLaw (fun ω => S (fun j => U (j + 1) ω))
      (markovChainLaw (Measure.dirac a) μ.additiveWalk) P :=
    hsim.congr (Filter.Eventually.of_forall fun ω =>
      funext fun n => (heq (fun i => U i ω) n).symm)
  -- An i.i.d. sequence and its tail have the same product law, so their partial sums agree in law.
  exact HasLaw.comp_of_hasLaw_comp hS.aemeasurable
    ((hindep.precomp Nat.succ_injective).hasLaw_infinitePi (fun j => hlaw (j + 1))
      (by fun_prop))
    (hindep.hasLaw_infinitePi hlaw (by fun_prop)) htail

end TauCeti.Probability
