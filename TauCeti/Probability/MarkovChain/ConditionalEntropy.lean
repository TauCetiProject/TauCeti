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
import TauCeti.InformationTheory.PartitionEntropy.Conditional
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
* `MeasureTheory.Measure.conditionalPartitionEntropy_eval_add_markovChainLaw`: if `a` is
  a countable label of the history `X 0, …, X k` that determines `X k`, then
  `H(X (k + d) | a)` is the mean entropy of the `d`-step transition law from `X k`.
* `MeasureTheory.Measure.condExpCountablePartitionEntropy_comap_eval_add_markovChainLaw`: the
  resulting chain rule on a countable state space, which expresses
  `H(a | X (k + d)) + H(X (k + d))` as `H(a)` plus that mean entropy.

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

section LaterState

variable [MeasurableSingletonClass α]

/-- **The entropy of a later state given the history.** Let `a` be a countable label of the history
`X 0, …, X k` of a Markov chain started from a finite initial measure, whose states are measurable
points, and suppose that `a` determines `X k`. Then the conditional entropy of `X (k + d)` given
`a` is the mean, over the state `X k`, of the entropy of the `d`-step transition law from that
state. -/
theorem conditionalPartitionEntropy_eval_add_markovChainLaw [IsFiniteMeasure ν] {k : ℕ} (d : ℕ)
    {a : (ℕ → α) → ι} (ha : ∀ i, MeasurableSet[Filtration.piLE k] (a ⁻¹' {i})) {f : ι → α}
    (hf : ∀ x, f (a x) = x k) :
    conditionalPartitionEntropy (markovChainLaw ν κ) (fun x => x (k + d)) a =
      ∫⁻ x, countablePartitionEntropy ((κ ^ d) (x k)) id ∂markovChainLaw ν κ := by
  let : MeasurableSpace ι := ⊤
  have ham : Measurable a :=
    measurable_to_countable' fun i => Filtration.piLE.le k _ (ha i)
  -- Both sides are sums over the atoms of `a`, on each of which `X k` is constant.
  simp_rw [← hf]
  rw [conditionalPartitionEntropy_eq_tsum_cond _ ham,
    ← lintegral_map (f := fun i => countablePartitionEntropy ((κ ^ d) (f i)) id)
      (measurable_of_countable _) ham, lintegral_countable']
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply ham (measurableSet_singleton i), mul_comm]
  rcases eq_or_ne (markovChainLaw ν κ (a ⁻¹' {i})) 0 with h0 | h0
  · simp [h0]
  congr 1
  simp only [countablePartitionEntropy_def, measureReal_def, Set.preimage_id_eq, id_eq]
  refine tsum_congr fun y => ?_
  rw [cond_apply (Filtration.piLE.le k _ (ha i)),
    Measure.markovChainLaw_inter_preimage_eval_add_of_const ν κ (ha i)
      (fun x hx => by rw [← hf x, show a x = i from hx]) (measurableSet_singleton y),
    ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-- **The chain rule between the history and a later state.** Let `a` be a countable label of the
history `X 0, …, X k` of a Markov chain on a countable state space, started from a probability
measure, and suppose that `a` determines `X k`. Then `H(a | X (k + d)) + H(X (k + d))` is `H(a)`
plus the mean, over the state `X k`, of the entropy of the `d`-step transition law from that
state. -/
theorem condExpCountablePartitionEntropy_comap_eval_add_markovChainLaw [Countable α]
    [IsProbabilityMeasure ν] {k : ℕ} (d : ℕ) {a : (ℕ → α) → ι}
    (ha : ∀ i, MeasurableSet[Filtration.piLE k] (a ⁻¹' {i})) {f : ι → α} (hf : ∀ x, f (a x) = x k) :
    condExpCountablePartitionEntropy (markovChainLaw ν κ)
        (MeasurableSpace.comap (fun x : ℕ → α => x (k + d)) inferInstance) a +
      countablePartitionEntropy (markovChainLaw ν κ) (fun x => x (k + d)) =
    countablePartitionEntropy (markovChainLaw ν κ) a +
      ∫⁻ x, countablePartitionEntropy ((κ ^ d) (x k)) id ∂markovChainLaw ν κ := by
  let : MeasurableSpace ι := ⊤
  have hai (i : ι) : MeasurableSet (a ⁻¹' {i}) := Filtration.piLE.le k _ (ha i)
  have hX : Measurable fun x : ℕ → α => x (k + d) := measurable_pi_apply _
  -- Expand the entropy of the pair `(a, X (k + d))` in both orders.
  rw [condExpCountablePartitionEntropy_comap_eq_conditionalPartitionEntropy hX
      fun i => (hai i).nullMeasurableSet, add_comm,
    ← countablePartitionEntropy_pair_eq_add (measurable_to_countable' hai),
    ← Measure.conditionalPartitionEntropy_eval_add_markovChainLaw ν κ d ha hf,
    ← countablePartitionEntropy_pair_eq_add hX]
  exact countablePartitionEntropy_comp_of_injective (fun x => (x (k + d), a x)) Prod.swap_injective

end LaterState

end MeasureTheory.Measure
