/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
public import TauCeti.Probability.Process.Excursion.MarkovChain
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.MarkovChain.Returns

/-!
# Excursions of a Markov chain from an arbitrary initial law

Let `x` be a recurrent state of a Markov chain on a countable state space. Started at `x`, the
chain is a concatenation of independent excursions from `x` with a common law. This file proves
that the initial law does not matter: if the chain started from a probability `ν` enters `x` almost
surely, its successive excursions from `x`, the first of which begins at the first entrance to `x`,
are independent with the same common law `excursionLaw κ x`.

The path before the first entrance contains no visit to `x`, so the excursions of a path are those
of the path seen from its first entrance, and this shifted path has the law of the chain started at
`x` by the strong Markov property.

It follows that the sums of a function over the successive return cycles to `x` are independent
copies, from every such initial law, of the cycle sum of the chain started at `x`. The strong law
of large numbers then gives, from every such initial law, the almost sure convergence of their
averages to the integral of the function against the cycle occupation measure.

## Main statements

* `ProbabilityTheory.Kernel.IsRecurrent.hasLaw_excursion`: the sequence of excursions has the
  product law `Measure.infinitePi fun _ => excursionLaw κ x`.
* `ProbabilityTheory.Kernel.IsRecurrent.iIndepFun_sum_excursion`: the sums of a function over the
  successive return cycles are independent.
* `ProbabilityTheory.Kernel.IsRecurrent.identDistrib_sum_excursion_cycleSum`: each of them is
  distributed as the cycle sum of the chain started at `x`.
* `ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_smul_sum_excursion`: the strong law of
  large numbers for the sums over the successive return cycles.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.4.2 and Lemma 1.5.1.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.5, for the strong law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

open scoped Topology

namespace ProbabilityTheory.Kernel

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] {x : α} {ν : Measure α} [IsProbabilityMeasure ν]

/-- **The excursions of a chain from an arbitrary initial law.** Let `x` be a recurrent state of a
chain on a countable state space, and let the chain started from the probability `ν` enter `x`
almost surely. Then its successive excursions from `x` are independent, each with the excursion law
of `x`. -/
theorem IsRecurrent.hasLaw_excursion (hx : κ.IsRecurrent x)
    (hν : ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤) :
    HasLaw (fun (w : ℕ → α) k => excursion w x k)
      (Measure.infinitePi fun _ : ℕ => excursionLaw κ x) (markovChainLaw ν κ) := by
  have hret : ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ, {n | w n = x}.Infinite :=
    (κ.ae_infinite_setOf_eq_markovChainLaw_dirac_iff x).mpr (isRecurrent_iff.mp hx)
  have hE : Measurable fun (w : ℕ → α) k => excursion w x k :=
    .of_eval fun k => measurable_excursion x k (measurableSet_singleton x)
  -- The path seen from its first entrance to `x` has the law of the chain started at `x`.
  set σ := successiveVisit (fun n (w : ℕ → α) => w n) x 0
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) σ :=
    Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton x) 0
  have hσtop : ∀ᵐ w ∂markovChainLaw ν κ, σ w ≠ ⊤ := by
    simpa only [σ, successiveVisit_zero] using hν
  have hlaw : (markovChainLaw ν κ).map (stoppedValue (fun n => (shift α)^[n]) σ) =
      markovChainLaw (Measure.dirac x) κ := by
    have h := Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul ν κ
      (measurableSet_singleton x) 0
    rwa [Measure.restrict_eq_self_of_ae_mem hσtop,
      (measure_congr (eventuallyEqSet_univ.2 hσtop)).trans measure_univ, one_smul] at h
  have hθm : Measurable (stoppedValue (fun n => (shift α)^[n]) σ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hσ.measurable'
  -- Its excursions are those of the path.
  have hcongr : (fun (w : ℕ → α) k => excursion w x k) =ᵐ[markovChainLaw ν κ]
      (fun w k => excursion w x k) ∘ stoppedValue (fun n => (shift α)^[n]) σ := by
    filter_upwards [hσtop, ae_of_ae_map hθm.aemeasurable (hlaw ▸ hret)] with w hw hinf
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
    have hθ : stoppedValue (fun n => (shift α)^[n]) σ w = fun i => w (n + i) := by
      funext i
      rw [stoppedValue_of_eq (i := n) hn.symm, shift_iterate_apply, add_comm]
    have hσw : σ w = Function.hittingAfter w {x} 0 := by simp only [σ, successiveVisit_zero]
    have hne : ∀ i < n, w i ≠ x := fun i hi =>
      Function.notMem_of_lt_hittingAfter (Nat.zero_le i)
        (by rw [← hσw, ← hn]; exact_mod_cast hi)
    rw [hθ] at hinf
    funext k
    simp only [Function.comp_apply, hθ]
    exact excursion_eq_of_forall_ne hne (exists_visitCount_of_infinite hinf (k + 1))
  refine ⟨hE.aemeasurable, ?_⟩
  rw [Measure.map_congr hcongr, ← Measure.map_map hE hθm, hlaw]
  simpa only [pathLaw_def, excursionProcess_apply] using pathLaw_excursionProcess_eq_infinitePi hret

/-- The sums of `h` over the successive return cycles to a recurrent state `x` are independent, for
the chain started from any probability from which it enters `x` almost surely. -/
theorem IsRecurrent.iIndepFun_sum_excursion {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    (hx : κ.IsRecurrent x)
    (hν : ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤) (h : α → M) :
    ProbabilityTheory.iIndepFun (fun j (w : ℕ → α) => h x + ((excursion w x j).map h).sum)
      (markovChainLaw ν κ) := by
  have hE := hx.hasLaw_excursion hν
  have hind : ProbabilityTheory.iIndepFun (fun k (w : ℕ → α) => excursion w x k)
      (markovChainLaw ν κ) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi
      (fun k => (measurePreserving_eval_infinitePi _ k).hasLaw.comp hE) hE.aemeasurable).2 hE
  exact hind.comp (fun _ l => h x + (l.map h).sum) fun _ => .of_discrete

/-- The sum of `h` over a return cycle to a recurrent state `x`, for the chain started from any
probability from which it enters `x` almost surely, is distributed as the cycle sum of `h` for the
chain started at `x`. -/
theorem IsRecurrent.identDistrib_sum_excursion_cycleSum {M : Type*} [AddCommMonoid M]
    [MeasurableSpace M] (hx : κ.IsRecurrent x)
    (hν : ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤) (h : α → M) (j : ℕ) :
    IdentDistrib (fun w => h x + ((excursion w x j).map h).sum) (cycleSum x h)
      (markovChainLaw ν κ) (markovChainLaw (Measure.dirac x) κ) := by
  have hE : HasLaw (fun w => excursion w x j) (excursionLaw κ x) (markovChainLaw ν κ) :=
    (measurePreserving_eval_infinitePi _ j).hasLaw.comp (hx.hasLaw_excursion hν)
  have hE₀ : HasLaw (fun w => excursion w x 0) (excursionLaw κ x)
      (markovChainLaw (Measure.dirac x) κ) :=
    (measurePreserving_eval_infinitePi _ 0).hasLaw.comp
      (hx.hasLaw_excursion (ae_hittingAfter_zero_ne_top_markovChainLaw_dirac κ x))
  refine ((hE.identDistrib hE₀).comp (u := fun l => h x + (l.map h).sum) .of_discrete).trans
    (.of_ae_eq (Measurable.of_discrete.comp_aemeasurable hE₀.aemeasurable) ?_)
  -- The first cycle of the chain started at `x` is the one over which the cycle sum is taken.
  filter_upwards [hx.ae_hittingAfter_one_ne_top, markovChainLaw_dirac_ae_apply_zero κ x]
    with w hw h0
  exact (cycleSum_eq_add_sum_excursion_zero h0 hw h).symm

/-- **The strong law for excursion sums.** At a recurrent state `x` of a chain on a countable
state space, let `h`, with values in a Banach space, be integrable for the cycle occupation
measure. For the chain started from any probability from which it enters `x` almost surely, the sums
`h x + ∑_{y ∈ excursion w x j} h y` of `h` over the successive return cycles are independent copies
of the cycle sum of `h`, so their averages converge almost surely to
`∫ h ∂(κ.cycleOccupation x)`. -/
theorem IsRecurrent.ae_tendsto_inv_smul_sum_excursion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hx : κ.IsRecurrent x)
    (hν : ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤) {h : α → E}
    (hh : Integrable h (κ.cycleOccupation x)) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ range N, (h x + ((excursion w x j).map h).sum))
        atTop (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  borelize E
  have hid := hx.identDistrib_sum_excursion_cycleSum hν h
  filter_upwards [strong_law_ae _ ((hid 0).integrable_iff.2 (integrable_cycleSum hh))
    (fun i j hij => (hx.iIndepFun_sum_excursion hν h).indepFun hij)
    fun j => (hid j).trans (hid 0).symm] with w hw
  rwa [(hid 0).integral_eq, hx.integral_cycleSum hh] at hw

end ProbabilityTheory.Kernel
