/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.ConditionallyIID.StrongLaw
-- Non-public: the π-system criterion for weak convergence is used only inside proofs.
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const

/-!
# The empirical measures of a conditionally i.i.d. process converge weakly

The conditional strong law gives, for each *fixed* measurable set, almost-sure convergence of the
empirical frequencies of a conditionally i.i.d. process to the mass the directing measure gives
that set. This file makes the limit a statement about the empirical measures themselves: almost
surely, `empiricalMeasure (X · ω) n → ν ω` in the topology of convergence in distribution on
`ProbabilityMeasure α`.

Weak convergence tests against all bounded continuous functions at once, so the null set has to be
chosen before the test function is seen, and the fixed-set statement cannot simply be quantified
afterwards — outside a countable family of sets that interchange is false (see
`ConditionallyIID/StrongLaw.lean`). What makes the upgrade go through is that a second-countable
topology has a countable test class: the finite intersections of a countable basis, on which
`ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall` provides a single null set, and
from which `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem` recovers weak convergence —
they form a π-system containing arbitrarily small neighbourhoods of every point.

The hypotheses on the state space are topological, not standard Borel: a second-countable
topology whose open sets are measurable is all the argument uses. In particular a Polish space
with its Borel σ-algebra qualifies.

## Main results

* `ConditionallyIIDWith.tendsto_empiricalMeasure_ae` — almost surely, the empirical measures
  converge weakly to the directing measure.
* `tendsto_pi_empiricalMeasureOfFintype_preimage_nhds` — the i.i.d. case in probability: under
  the product law of `n + 1` copies of `μ`, the empirical measure lies in a given neighbourhood of
  `μ` with probability tending to one.

The de Finetti endpoint, where the directing measure of an *exchangeable* process has to be
produced first, is `deFinetti_empiricalMeasure` in `DeFinetti/EmpiricalMeasure.lean`.

## References

* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles* (Springer, 2005), §1.1.

No material is adapted from `cameronfreer/exchangeability`, which does not treat empirical measures.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace

open scoped Topology

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [TopologicalSpace α]
  [SecondCountableTopology α] [OpensMeasurableSpace α]
  {μ : Measure Ω} {X : ℕ → Ω → α} {ν : Ω → ProbabilityMeasure α}

/-- **The empirical measures of a conditionally i.i.d. process converge weakly to its directing
measure, almost surely.** The convergence is in the topology of convergence in distribution on
`ProbabilityMeasure α`, and the null set is one and the same for every test function.

This is the measure-valued form of `ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae`, which
gives the same limit one measurable set at a time. It does not follow by interchanging the
quantifiers there, since no null set serves every measurable set at once; second countability is
what makes countably many instances suffice, through
`ConditionallyIIDWith.tendsto_empiricalMeasure_apply_ae_forall`. -/
theorem ConditionallyIIDWith.tendsto_empiricalMeasure_ae [IsFiniteMeasure μ]
    (h : ConditionallyIIDWith μ X ν) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empiricalMeasure (fun i => X i ω) n) atTop (𝓝 (ν ω)) := by
  obtain ⟨B, hB⟩ := exists_seq_basis α
  set T : Finset ℕ → Set α := fun s => ⋂ i ∈ s, B i with hT
  have hBopen : ∀ i, IsOpen (B i) := fun i => hB.isOpen (Set.mem_range_self i)
  have hTmeas : ∀ s, MeasurableSet (T s) := fun s =>
    s.measurableSet_biInter fun i _ => (hBopen i).measurableSet
  -- The finite intersections of the basis sets are a countable π-system of measurable sets
  -- containing arbitrarily small neighbourhoods of every point.
  have hpi : IsPiSystem (Set.range T) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact ⟨s ∪ t, by
      simp only [hT, ← Finset.set_biInter_coe, Finset.coe_union, Set.biInter_union]⟩
  filter_upwards [h.tendsto_empiricalMeasure_apply_ae_forall (B := T) hTmeas] with ω hω
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ (fun u hu x hxu => ?_) ?_
  · rintro _ ⟨s, rfl⟩
    exact hTmeas s
  · obtain ⟨-, ⟨i, rfl⟩, hxi, hiu⟩ := hB.exists_subset_of_mem_open hxu hu
    exact ⟨T {i}, Set.mem_range_self _, by simpa [hT] using (hBopen i).mem_nhds hxi,
      by simpa [hT] using hiu⟩
  · rintro _ ⟨s, rfl⟩
    exact NNReal.tendsto_coe.1 <| by
      simpa only [← ProbabilityMeasure.measureReal_eq_coe_coeFn, measureReal_def] using hω s

/-- **Empirical measures of i.i.d. samples concentrate.** Under the product law of `n + 1`
independent copies of a probability measure `μ`, the empirical measure of the sample lies in a
given neighbourhood `U` of `μ` (for the topology of convergence in distribution) with probability
tending to one. This is the in-probability form of Varadarajan's theorem, the i.i.d. case of
`ConditionallyIIDWith.tendsto_empiricalMeasure_ae`. -/
theorem tendsto_pi_empiricalMeasureOfFintype_preimage_nhds (μ : ProbabilityMeasure α)
    {U : Set (ProbabilityMeasure α)} (hU : U ∈ 𝓝 μ) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin (n + 1) => (μ : Measure α))
      (empiricalMeasureOfFintype ⁻¹' U)) atTop (𝓝 1) := by
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ => (μ : Measure α)
  have hlaw (i : ℕ) : P.map (fun ω => ω i) = μ := Measure.infinitePi_map_eval _ i
  have hindep : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → α) => ω i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hident (i : ℕ) : ProbabilityTheory.IdentDistrib (fun ω : ℕ → α => ω i) (fun ω => ω 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hlaw, hlaw]⟩
  have hdir : (⟨P.map (fun ω => ω 0), (hlaw 0).symm ▸ inferInstance⟩ :
      ProbabilityMeasure α) = μ := Subtype.ext (hlaw 0)
  have hae :=
    (ConditionallyIIDWith.of_iIndepFun_identDistrib hindep hident).tendsto_empiricalMeasure_ae
  simp only [hdir] at hae
  -- The sets where the empirical measures stay in `U` from time `n` on increase to a full set.
  set B : ℕ → Set (ℕ → α) := fun n => {ω | ∀ m ≥ n, empiricalMeasure (fun i => ω i) m ∈ U}
  have hB : Monotone B := fun n k hnk ω hω m hm => hω m (hnk.trans hm)
  have hfull : P (⋃ n, B n) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_congr (ae_eq_univ.2 (ae_iff.1 ?_))
    filter_upwards [hae] with ω hω
    exact Set.mem_iUnion.2 (eventually_atTop.1 (hω.eventually hU))
  -- The first `n + 1` coordinates of the infinite product have the finite product law.
  have hpi (n : ℕ) : P.map (fun ω (i : Fin (n + 1)) => ω i) =
      Measure.pi fun _ : Fin (n + 1) => (μ : Measure α) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hle (n : ℕ) : P (B n) ≤ Measure.pi (fun _ : Fin (n + 1) => (μ : Measure α))
      (empiricalMeasureOfFintype ⁻¹' U) := by
    rw [← hpi n]
    refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply
      (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable _)
    have h := hω n le_rfl
    rwa [show empiricalMeasure (fun i => ω i) n =
        empiricalMeasureOfFintype (fun i : Fin (n + 1) => ω i) from Subtype.ext
      ((empiricalMeasure_toMeasure_eq_empiricalFiniteMeasure _ n).trans
        (empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure _).symm)] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hfull ▸ tendsto_measure_iUnion_atTop hB) tendsto_const_nhds hle fun n => ?_
  exact prob_le_one

end Probability

end TauCeti
