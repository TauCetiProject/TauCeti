/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime.Disjoint
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.MarkovChain.StrongMarkov.Iterate
import TauCeti.Probability.WithTop

/-!
# A Markov chain watched at its successive disjoint hits of a set

Watch a Markov chain at its successive disjoint hits `σ₀ < σ₁ < …` of a set `A`
(`TauCeti.Probability.disjointHits`): `σ_(k+1)` is the first time after `σ_k` at which the chain is
in `A` at a point other than the one at time `σ_k`. This gives a skeleton, the points at the times
`σ_k`, and durations, the differences `σ_(k+1) - σ_k`.

Suppose that from every starting point in a part of `A` that the skeleton does not leave, the next
skeleton point is independent of the time `σ₁` needed to reach it, and that `σ₁` has the same law
`ρ` from all these points. Then the skeleton is itself a Markov chain, the durations are independent
with law `ρ`, and the whole sequence of durations is independent of the skeleton. This is how the
random walks on two successive graphs approximating a self-similar set are compared: the one-step
hypothesis is a computation in the cells at one vertex of the coarser graph, and the conclusion is
that the walk on the finer graph is the walk on the coarser one, slowed down by independent random
durations.

The proof applies the strong Markov property at the iterates of the stopping time `σ₁`
(`MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`): for a path that
starts in `A`, restarting it at `σ₁`, `k` times in a row, gives the path seen from `σ_k`
(`TauCeti.Probability.iterate_stoppedValue_shift_disjointHits`).

## Main results

* `MeasureTheory.Measure.markovChainLaw_map_prodMk_skeleton_durations_eq_prod`: the joint law of
  the skeleton and the durations.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, §2, Definition 2.14,
  Lemma 2.15 and the paragraph after Lemma 2.16.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableEq α] [MeasurableSpace β] {κ : Kernel α α}
  [IsMarkovKernel κ] {η : Kernel β β} [IsMarkovKernel η] {A : Set α} {ι : β → α} {ρ : Measure ℕ}

/-- The chain watched at the iterates of the stopping time `σ₁`. Almost surely it starts in `A`, and
each of its restarts at the next disjoint hit has a next disjoint hit. -/
private theorem markovChainLaw_map_prodMk_iterate_disjointHits_one_and_ae_ne_top
    (ν : Measure β) (hA : MeasurableSet A) (hι : Measurable ι) (hιA : ∀ b, ι b ∈ A)
    (h : ∀ b, (markovChainLaw (Measure.dirac (ι b)) κ).map
        (fun ω ↦ (skeleton A ω 1, disjointHits A ω 1)) =
      ((η b).map ι).prod (ρ.map WithTop.some)) :
    (markovChainLaw (ν.map ι) κ).map
        (fun ω ↦ (fun k ↦ (stoppedValue (fun n ↦ (shift α)^[n])
            fun ω ↦ disjointHits A ω 1)^[k] ω 0,
          fun k ↦ (disjointHits A ((stoppedValue (fun n ↦ (shift α)^[n])
            fun ω ↦ disjointHits A ω 1)^[k] ω) 1).untopD 0)) =
      ((markovChainLaw ν η).map fun z k ↦ ι (z k)).prod (Measure.infinitePi fun _ ↦ ρ) ∧
    ∀ᵐ ω ∂markovChainLaw (ν.map ι) κ, ω 0 ∈ A ∧ ∀ k, disjointHits A
      ((stoppedValue (fun n ↦ (shift α)^[n]) fun ω ↦ disjointHits A ω 1)^[k] ω) 1 ≠ ⊤ := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty ν, Measure.markovChainLaw_eq_comp]
  have hone (b : β) := map_disjointHits_eq_of_map_prodMk_eq_prod hA (h b)
  have : IsProbabilityMeasure (ρ.map WithTop.some) := hone b₀ ▸ inferInstance
  have := Measure.isProbabilityMeasure_of_map (μ := ρ) (f := WithTop.some)
    Measurable.of_discrete.aemeasurable
  have hρ : ρ {0} = 0 := measure_singleton_eq_zero_of_map_disjointHits_eq hA (hone b₀) one_pos
  have hhit := measurable_disjointHits (S := α) hA 1
  have hlaw := Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod (κ := κ) (η := η)
    (ρ := ρ) ν (Filtration.adapted_piLE.isStoppingTime_disjointHits hA 1) hι fun b ↦ by
      rw [← h b]
      refine Measure.map_congr ?_
      filter_upwards [ae_ne_top_of_map_eq_map_coe hhit.aemeasurable (hone b)] with ω hω
      obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hω
      rw [stoppedValue_of_eq_natCast (τ := fun ω ↦ disjointHits A ω 1) ht, skeleton_of_eq ht]
  refine ⟨hlaw, .and ?_ ?_⟩
  · refine ae_of_ae_map (f := fun ω : ℕ → α ↦ ω 0) (p := (· ∈ A))
      (measurable_pi_apply 0).aemeasurable ?_
    rw [markovChainLaw_map_eval_zero]
    exact (ae_map_iff hι.aemeasurable hA).2 (.of_forall hιA)
  · -- A missing hit would read as a duration `0`, which has probability `0` under `ρ`.
    have hpos : ∀ᵐ d ∂Measure.infinitePi fun _ : ℕ ↦ ρ, ∀ k, d k ≠ 0 := ae_all_iff.2 fun k ↦
      (measurePreserving_eval_infinitePi (fun _ ↦ ρ) k).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 hρ)
    have hpair := ae_of_ae_map (p := fun p : (ℕ → α) × (ℕ → ℕ) ↦ ∀ k, p.2 k ≠ 0)
      (measurable_prodMk_iterate_stoppedValue hhit).aemeasurable
      (hlaw ▸ Measure.quasiMeasurePreserving_snd.ae hpos)
    filter_upwards [hpair] with ω hω k hk
    exact hω k (by rw [hk, WithTop.untopD_top])

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableEq α] [MeasurableSpace β] {κ : Kernel α α}
  [IsMarkovKernel κ] {η : Kernel β β} [IsMarkovKernel η] {A : Set α} {ι : β → α} {ρ : Measure ℕ}

/-- **A Markov chain watched at its successive disjoint hits.** Suppose that, for the chain of `κ`
started at any of the points `ι b` of `A`, the point and the time of the next disjoint hit of `A`
are independent, the first with the law of `ι` under `η b` and the second with a law `ρ` on `ℕ`, the
same for all `b`. Start the chain from the image under `ι` of a measure `ν`, and watch it at its
successive disjoint hits of `A`. Then the joint law of the skeleton and the durations is the product
of the image under `ι` of the path law of `η` from `ν` and of the infinite power of `ρ`.

When `ν` is a probability measure, this says that the skeleton is the image under `ι` of the chain
of `η` started from `ν`, that the durations are independent with law `ρ`, and that the skeleton and
the durations are independent of each other. -/
theorem markovChainLaw_map_prodMk_skeleton_durations_eq_prod (ν : Measure β)
    (hA : MeasurableSet A) (hι : Measurable ι) (hιA : ∀ b, ι b ∈ A)
    (h : ∀ b, (markovChainLaw (dirac (ι b)) κ).map
        (fun ω ↦ (skeleton A ω 1, disjointHits A ω 1)) =
      ((η b).map ι).prod (ρ.map WithTop.some)) :
    (markovChainLaw (ν.map ι) κ).map (fun ω ↦ (skeleton A ω, durations A ω)) =
      ((markovChainLaw ν η).map fun z k ↦ ι (z k)).prod (infinitePi fun _ ↦ ρ) := by
  obtain ⟨hlaw, hfin⟩ :=
    markovChainLaw_map_prodMk_iterate_disjointHits_one_and_ae_ne_top ν hA hι hιA h
  rw [← hlaw]
  refine map_congr ?_
  filter_upwards [hfin] with ω hω
  have hk (k : ℕ) := disjointHits_ne_top_of_iterate (k := k) hω.1 fun j _ ↦ hω.2 j
  exact Prod.ext (funext fun k ↦ skeleton_eq_iterate_stoppedValue hω.1 (hk k))
    (funext fun k ↦ durations_eq_iterate_stoppedValue hω.1 k)

end MeasureTheory.Measure
