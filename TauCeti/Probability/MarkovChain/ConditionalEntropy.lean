/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.Tail.Basic
import TauCeti.InformationTheory.CondExpPartitionEntropy.ReverseFiltration
import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# Conditional entropy of the history of a Markov chain given its future

Let `X` be the coordinate process on path space `ℕ → α` under the path law `markovChainLaw ν κ`
of a homogeneous Markov chain, and let `a` be a countable label of the history `X 0, …, X n`. By
the Markov property, the future after time `n` carries no information about the history beyond
`X n`. This file records the consequence for conditional entropies
(`TauCeti.condExpCountablePartitionEntropy`):

* `MeasureTheory.Measure.condExpCountablePartitionEntropy_markovChainLaw_of_le_comap_shift_iterate`
  says that for every σ-algebra `m` between that of `X n` and that of the future path
  `(X (n + k))ₖ`, `H(a | m) = H(a | X n)`. Taking `m` to be the future σ-algebra gives
  `H(a | X j, j ≥ n) = H(a | X n)`.
* `MeasureTheory.Measure.condExpCountablePartitionEntropy_sup_pathTail_markovChainLaw`: the case
  of `X n` together with the tail σ-algebra, `H(a | X n, 𝒯) = H(a | X n)`.
* `MeasureTheory.Measure.tendsto_condExpCountablePartitionEntropy_comap_eval_markovChainLaw`:
  for a label of the history up to some time `k` with finite entropy, `H(a | X n) → H(a | 𝒯)` as
  `n → ∞`, where `𝒯` is the tail σ-algebra.

These are the steps through which the entropy of a random walk is related to its tail
σ-algebra: they reduce conditioning on the future or on the tail to conditioning on a single
state.

## References

* Russell Lyons and Yuval Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, proof of Theorem 14.7.
* V. A. Kaimanovich and A. M. Vershik, *Random walks on discrete groups: boundary and entropy*,
  Ann. Probab. 11 (1983), 457–490.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {α ι : Type*} [MeasurableSpace α] [Countable ι] (ν : Measure α) (κ : Kernel α α)
  [IsMarkovKernel κ]

/-- **Conditioning the history on the future is conditioning on the present.** For a finite
initial measure, a countable label `a` of the history `X 0, …, X n`, and a σ-algebra `m` that
contains the information of `X n` and is contained in that of the future path `(X (n + k))ₖ`,
the conditional entropy of `a` given `m` is its conditional entropy given `X n`. -/
theorem condExpCountablePartitionEntropy_markovChainLaw_of_le_comap_shift_iterate
    [IsFiniteMeasure ν] {n : ℕ} {m : MeasurableSpace (ℕ → α)}
    (hnm : MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance ≤ m)
    (hm : m ≤ MeasurableSpace.comap ((shift α)^[n]) MeasurableSpace.pi) {a : (ℕ → α) → ι}
    (ha : ∀ i, MeasurableSet[Filtration.piLE n] (a ⁻¹' {i})) :
    condExpCountablePartitionEntropy (markovChainLaw ν κ) m a =
      condExpCountablePartitionEntropy (markovChainLaw ν κ)
        (MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance) a :=
  (condExpCountablePartitionEntropy_congr fun i => by
    simpa only [condAtomProb_def] using
      (Measure.condExp_indicator_markovChainLaw_of_le_comap_shift_iterate ν κ hnm hm
        (ha i)).symm).trans
    (condExpCountablePartitionEntropy_def _ _ _).symm

/-- **The tail adds nothing to the present.** For a finite initial measure and a countable label
`a` of the history `X 0, …, X n`, conditioning `a` on `X n` together with the tail σ-algebra
gives the same entropy as conditioning on `X n` alone. -/
theorem condExpCountablePartitionEntropy_sup_pathTail_markovChainLaw [IsFiniteMeasure ν]
    {n : ℕ} {a : (ℕ → α) → ι} (ha : ∀ i, MeasurableSet[Filtration.piLE n] (a ⁻¹' {i})) :
    condExpCountablePartitionEntropy (markovChainLaw ν κ)
        (MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance ⊔ pathTail α) a =
      condExpCountablePartitionEntropy (markovChainLaw ν κ)
        (MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance) a := by
  refine Measure.condExpCountablePartitionEntropy_markovChainLaw_of_le_comap_shift_iterate ν κ
    le_sup_left (sup_le ?_ ?_) ha
  · rw [← tailFamily_coord_eq_comap_shift_iterate]
    exact (measurable_tailFamily_of_le (X := fun k (x : ℕ → α) => x k) le_rfl).comap_le
  · rw [pathTail_eq_iInf_comap_shift_iterate]
    exact iInf_le _ n

/-- **Entropy given the present state converges to entropy given the tail.** For a probability
initial measure and a countable label `a` of finite entropy that is a function of the history
`X 0, …, X k`, the conditional entropy of `a` given `X n` tends to its conditional entropy given
the tail σ-algebra as `n → ∞`. -/
theorem tendsto_condExpCountablePartitionEntropy_comap_eval_markovChainLaw
    [IsProbabilityMeasure ν] {k : ℕ} {a : (ℕ → α) → ι}
    (ha : ∀ i, MeasurableSet[Filtration.piLE k] (a ⁻¹' {i}))
    (hH : countablePartitionEntropy (markovChainLaw ν κ) a ≠ ∞) :
    Tendsto (fun n => condExpCountablePartitionEntropy (markovChainLaw ν κ)
        (MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance) a) atTop
      (𝓝 (condExpCountablePartitionEntropy (markovChainLaw ν κ) (pathTail α) a)) := by
  have hanti : Antitone fun n => MeasurableSpace.comap ((shift α)^[n]) MeasurableSpace.pi :=
    fun i j hij => by
      simpa only [tailFamily_coord_eq_comap_shift_iterate] using
        tailFamily_antitone (fun k (x : ℕ → α) => x k) hij
  have h := tendsto_condExpCountablePartitionEntropy_iInf hanti
    (measurable_shift_iterate 0).comap_le hH
  rw [← pathTail_eq_iInf_comap_shift_iterate] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  refine Measure.condExpCountablePartitionEntropy_markovChainLaw_of_le_comap_shift_iterate ν κ ?_
    le_rfl fun i => Filtration.piLE.mono hn _ (ha i)
  rw [← tailFamily_coord_eq_comap_shift_iterate]
  exact (measurable_tailFamily_of_le (X := fun k (x : ℕ → α) => x k) le_rfl).comap_le

end MeasureTheory.Measure
