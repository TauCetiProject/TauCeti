/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
import TauCeti.Probability.Gibbs.EventFrequency

/-!
# Frequencies of neighbourhood configurations on a coding set

Besag's coding estimator is consistent when every type of neighbourhood configuration is seen often
enough along the coding set. This file gives the lower bound for these frequencies under any Gibbs
measure of an admissible potential. Let the sites `i` of a set `C` have pairwise disjoint finite
blocks of sites, enumerated by `nb i : κ → I`; in the application, `i` is a site of a coding set and
its block is its neighbourhood. Suppose that the Gibbs distribution of each block gives the
configurations in a set `A ⊆ E^κ` probability at least `c ρ^κ(A)`, whatever the configuration
off the block. Then the proportion of the sites of `C ∩ D_n` whose block configuration lies in `A`
is at least `c ρ^κ(A) - ε` with probability tending to one, for windows `D_n` with
`#(C ∩ D_n) → ∞`.

## Main statements

* `TauCeti.Potential.tendsto_measure_codingFrequency_le`: the lower bound in probability for the
  frequencies of block configurations.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), Lemma 5.1, p. 194.
  There the lower bound is `(c / 2) ρ^κ(A)`, almost surely in the limit inferior.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal Finset

namespace TauCeti.Potential

variable {I E ι κ : Type*} [MeasurableSpace E] [TopologicalSpace E] [DecidableEq I] [Countable I]
  [Fintype κ] {Φ : Potential I E} (ρ : Measure E) [SigmaFinite ρ] [NeZero ρ]
  (Γ : Type*) [Group Γ] [MulAction Γ I]

/-- **Frequencies of neighbourhood configurations on a coding set.** Let `μ` be a finite Gibbs
measure of an admissible potential, let the sites `nb i k`, `k : κ`, form pairwise disjoint blocks
for `i ∈ C`, and let `A` be a measurable set of block configurations. Suppose that for `i ∈ C` the
Gibbs distribution of the `i`-th block gives `A` probability at least `c ρ^κ(A)` for almost every
boundary condition. If `#(C ∩ D_n) → ∞`, then for every `ε > 0` the proportion of the `i ∈ C ∩ D_n`
whose block configuration lies in `A` is larger than `c ρ^κ(A) - ε` off a set whose measure
tends to `0`. -/
theorem tendsto_measure_codingFrequency_le (hΦ : Φ.IsAdmissible ρ) (nb : ι → κ → I) {C : Set ι}
    [DecidablePred (· ∈ C)] (hnb : C.PairwiseDisjoint fun i ↦ range (nb i))
    {μ : Measure (⊤ : Subshift Γ I E)} [IsFiniteMeasure μ]
    (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ) {A : Set (κ → E)} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {c : ℝ}
    (hblock : ∀ i ∈ C, ∀ᵐ ω ∂μ, ENNReal.ofReal c * (Measure.pi fun _ : κ ↦ ρ) A ≤
      Φ.gibbsDistributionWith ρ (Finset.univ.image (nb i)) ω.val {x | (fun k ↦ x (nb i k)) ∈ A})
    {α : Type*} {l : Filter α} {D : α → Finset ι}
    (hD : Tendsto (fun n ↦ #{i ∈ D n | i ∈ C}) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | (#{i ∈ D n | i ∈ C} : ℝ)⁻¹ *
      #{i ∈ D n | i ∈ C ∧ (fun k ↦ ω.val (nb i k)) ∈ A} ≤
        c * (Measure.pi fun _ : κ ↦ ρ).real A - ε}) l (𝓝 0) := by
  have hext (i j : ι) (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
      Measurable[(⊤ : Subshift Γ I E).exterior ↑(Finset.univ.image (nb i))]
        fun ω : (⊤ : Subshift Γ I E) ↦ fun k ↦ ω.val (nb j k) := by
    refine (@measurable_pi_iff _ _ _ (Subshift.exterior _ _) _ _).2 fun k ↦
      Subshift.measurable_apply_exterior ?_
    simpa using fun l hl ↦ (hnb hi hj hij).ne_of_mem ⟨l, rfl⟩ ⟨k, rfl⟩ hl
  have hm (i : ι) : Measurable fun ω : (⊤ : Subshift Γ I E) ↦ fun k ↦ ω.val (nb i k) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (nb i k)).comp measurable_subtypeVal
  have h := hμ.tendsto_measure_frequency_le (Λ := fun i ↦ Finset.univ.image (nb i))
    (B := fun i ↦ {ω | (fun k ↦ ω.val (nb i k)) ∈ A})
    (p := c * (Measure.pi fun _ : κ ↦ ρ).real A) hD (fun _ i _ ↦ hm i hA)
    (fun _ i hi j hj hij ↦
      hext i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij hA)
    (fun _ i hi ↦ (hblock i (Finset.mem_filter.1 hi).2).mono fun ω hω ↦ ?_) hε
  · simpa only [Finset.filter_filter, mem_ofPred_eq] using h
  · rw [gibbsSpecificationWith_kernel]
    refine (?_ : _ ≤ _).trans (hω.trans_eq (gibbsKernelWith_apply_preimage ..).symm)
    rw [ENNReal.ofReal_mul' measureReal_nonneg]
    gcongr
    exact ENNReal.ofReal_toReal_le

end TauCeti.Potential
