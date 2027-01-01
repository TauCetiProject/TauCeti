/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.HittingTime.Disjoint
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.MarkovChain.StrongMarkov.Iterate
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue.Basic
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

omit [MeasurableSpace α] [MeasurableEq α] in
/-- For a path that starts in `A`, suppose that the restarts at the next disjoint hit all have a
next disjoint hit. Then the skeleton consists of the starting points of the restarts, and the
durations are the times of their next disjoint hits. -/
private theorem skeleton_durations_eq_of_iterate {ω : ℕ → α} (h0 : ω 0 ∈ A)
    (h : ∀ k, disjointHits A
      ((stoppedValue (fun n ↦ (shift α)^[n]) fun ω ↦ disjointHits A ω 1)^[k] ω) 1 ≠ ⊤) (k : ℕ) :
    (stoppedValue (fun n ↦ (shift α)^[n]) fun ω ↦ disjointHits A ω 1)^[k] ω 0 = skeleton A ω k ∧
      (disjointHits A ((stoppedValue (fun n ↦ (shift α)^[n]) fun ω ↦ disjointHits A ω 1)^[k] ω)
        1).untopD 0 = durations A ω k := by
  have hfin : disjointHits A ω k ≠ ⊤ := by
    induction k with
    | zero => exact disjointHits_zero_of_mem h0 ▸ WithTop.natCast_ne_top 0
    | succ k ih =>
      obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast ih
      have hk := h k
      rw [iterate_stoppedValue_shift_disjointHits h0 ht] at hk
      rw [disjointHits_add ht]
      exact WithTop.add_ne_top.2 ⟨hk, WithTop.natCast_ne_top t⟩
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hfin
  have hk := h k
  rw [iterate_stoppedValue_shift_disjointHits h0 ht] at hk ⊢
  obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast hk
  have h0t : disjointHits A ((shift α)^[t] ω) 0 = (0 : ℕ) :=
    disjointHits_zero_of_mem (by simpa [← skeleton_of_eq ht] using skeleton_mem hfin)
  refine ⟨by simp [skeleton_of_eq ht], ?_⟩
  rw [← add_zero k, durations_add ht, durations_of_eq h0t hr, hr, Nat.cast_withTop,
    WithTop.untopD_coe, Nat.sub_zero]

omit [IsMarkovKernel κ] [IsMarkovKernel η] in
/-- If the first new skeleton point and the time at which it is reached are independent, and the
time has the law of `ρ`, then `ρ` is a probability measure without an atom at `0`, and it is the
law of the time by itself. -/
private theorem isProbabilityMeasure_and_apply_zero_and_map_disjointHits_one
    {P : Measure (ℕ → α)} {Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hA : MeasurableSet A)
    (h : P.map (fun ω ↦ (skeleton A ω 1, disjointHits A ω 1)) = Q.prod (ρ.map WithTop.some)) :
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
      P.map (fun ω ↦ disjointHits A ω 1) = ρ.map WithTop.some := by
  have hskel : Measurable fun ω : ℕ → α ↦ skeleton A ω 1 :=
    (measurable_pi_apply 1).comp (measurable_skeleton hA)
  have hhit := measurable_disjointHits (S := α) hA 1
  have hsome : Measurable (WithTop.some : ℕ → WithTop ℕ) := .of_discrete
  have hprob := (Measure.isProbabilityMeasure_map_iff (μ := P)
    (hskel.prodMk hhit).aemeasurable).2 inferInstance
  have : SFinite (ρ.map WithTop.some) := by
    by_contra hρ
    rw [h, Measure.prod_eq_zero_of_not_sfinite hρ] at hprob
    exact hprob.ne_zero _ rfl
  have hmap : P.map (fun ω ↦ disjointHits A ω 1) = ρ.map WithTop.some := by
    rw [← Measure.snd_map_prodMk hskel hhit, h, Measure.snd_prod]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hsome.aemeasurable).1
    (hmap ▸ (Measure.isProbabilityMeasure_map_iff hhit.aemeasurable).2 inferInstance), ?_, hmap⟩
  have h0 : ρ.map WithTop.some {((0 : ℕ) : WithTop ℕ)} = ρ {0} := by
    rw [Measure.map_apply hsome (measurableSet_singleton _)]
    congr 1
    ext n
    simp
  rw [← h0, ← hmap, Measure.map_apply hhit (measurableSet_singleton _),
    measure_eq_zero_iff_ae_notMem]
  refine .of_forall fun ω hω ↦ ?_
  have hle := natCast_le_disjointHits A ω 1
  rw [mem_preimage, mem_singleton_iff] at hω
  rw [hω, Nat.cast_le] at hle
  omega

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
  have (b : β) := (Measure.isProbabilityMeasure_map_iff (μ := η b) hι.aemeasurable).2 inferInstance
  have hone (b : β) := isProbabilityMeasure_and_apply_zero_and_map_disjointHits_one hA (h b)
  obtain ⟨_, hρ, -⟩ := hone b₀
  have hhit := measurable_disjointHits (S := α) hA 1
  have hlaw := Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod (κ := κ) (η := η)
    (ρ := ρ) ν (Filtration.adapted_piLE.isStoppingTime_disjointHits hA 1) hι fun b ↦ by
      rw [← h b]
      refine Measure.map_congr ?_
      filter_upwards [ae_ne_top_of_map_eq_map_coe hhit.aemeasurable (hone b).2.2] with ω hω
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
  have hk := skeleton_durations_eq_of_iterate hω.1 hω.2
  exact Prod.ext (funext fun k ↦ (hk k).1.symm) (funext fun k ↦ (hk k).2.symm)

end MeasureTheory.Measure
