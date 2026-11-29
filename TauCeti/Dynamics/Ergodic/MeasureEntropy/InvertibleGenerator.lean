/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
import TauCeti.InformationTheory.CondExpPartitionEntropy.Filtration

/-!
# Invertible systems with a one-sided generator have zero entropy

Let `e : X ≃ᵐ X` preserve a probability measure `μ`, and let `ξ` be a measurable countable label
of finite entropy that is a one-sided generator: the σ-algebras of the labels `ξ ∘ e^[k]`,
`k : ℕ`, generate the σ-algebra of `X` modulo `μ`-null sets. Then `h_μ(e) = 0`
(`TauCeti.measureEntropy_eq_zero_of_generator`).

By the Kolmogorov–Sinai theorem `h_μ(e) = h_μ(e, ξ)`. For every measure-preserving map `T`, a
countable label `a` and `N : ℕ`, the chain rule
`H(join_{n+1} a) = H(join_n a) + H(a | join_n a ∘ T)` gives
`H(join_{n+N} a) ≤ H(join_N a) + n H(a | join_N a ∘ T)`, hence `h(T, a) ≤ H(a | join_N a ∘ T)`
(`TauCeti.partitionEntropyRate_le_conditionalPartitionEntropy_comp`). When `e` is invertible, the
labels `ξ ∘ e^[k + 1]` still generate modulo null sets, since `e⁻¹` maps the σ-algebra generated
by the `ξ ∘ e^[k]` onto it; so `ξ` is measurable modulo null sets for the increasing limit of the
σ-algebras of `join_N ξ ∘ e`, and the conditional entropies `H(ξ | join_N ξ ∘ e)` tend to `0` by
martingale convergence (`TauCeti.tendsto_condExpCountablePartitionEntropy_iSup`).

## Main results

* `TauCeti.tendsto_conditionalPartitionEntropy_iteratedPartitionLabel_comp_of_generator`: for an
  invertible system and a one-sided generator `ξ`, `H(ξ | join_N ξ ∘ e) → 0`.
* `TauCeti.measureEntropy_eq_zero_of_generator`: an invertible system with a one-sided generator
  has zero Kolmogorov–Sinai entropy.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, proof of Proposition 4.7, p. 114.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable [IsProbabilityMeasure μ]

/-- For an invertible measure-preserving `e` and a one-sided generator `ξ` of finite entropy, the
conditional entropy of `ξ` given the next `N` labels tends to `0`. -/
theorem tendsto_conditionalPartitionEntropy_iteratedPartitionLabel_comp_of_generator
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) {ξ : X → ι} (hξ : Measurable ξ)
    (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (e^[k] x)) ‹_›] t ∧ s =ᵐ[μ] t) :
    Tendsto (fun N ↦ conditionalPartitionEntropy μ ξ (iteratedPartitionLabel e ξ N ∘ e)) atTop
      (𝓝 0) := by
  have hb (N : ℕ) : Measurable (iteratedPartitionLabel e ξ N ∘ e) :=
    (measurable_iteratedPartitionLabel e.measurable hξ N).comp e.measurable
  have hatoms (i : ι) : NullMeasurableSet (ξ ⁻¹' {i}) μ :=
    (hξ (measurableSet_singleton i)).nullMeasurableSet
  -- The σ-algebras of the next `N` labels form a filtration.
  let ℱ : Filtration ℕ mX :=
    { seq := fun N ↦ MeasurableSpace.comap (iteratedPartitionLabel e ξ N ∘ e) inferInstance
      mono' := fun N N' h ↦ by
        simp only [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (monotone_comap_iteratedPartitionLabel e ξ h)
      le' := fun N ↦ (hb N).comap_le }
  have hℱseq (N : ℕ) : ℱ N =
      (MeasurableSpace.comap (iteratedPartitionLabel e ξ N) inferInstance).comap e :=
    (MeasurableSpace.comap_comp ..).symm
  have hℱ (N : ℕ) : conditionalPartitionEntropy μ ξ (iteratedPartitionLabel e ξ N ∘ e) =
      condExpCountablePartitionEntropy μ (ℱ N) ξ :=
    (condExpCountablePartitionEntropy_comap_eq_conditionalPartitionEntropy (hb N) hatoms).symm
  simp_rw [hℱ]
  convert tendsto_condExpCountablePartitionEntropy_iSup ℱ hH
  -- `ξ` is measurable modulo null sets for the limit σ-algebra.
  have hle : (⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (e^[k] x)) ‹_›).comap e ≤
      ⨆ N, ℱ N := by
    simp_rw [hℱseq, ← MeasurableSpace.comap_iSup]
    exact MeasurableSpace.comap_mono (iSup_comap_iterate_le_iSup_comap_iteratedPartitionLabel e ξ)
  have hae (i : ι) : ∃ t, MeasurableSet[⨆ N, ℱ N] t ∧ ξ ⁻¹' {i} =ᵐ[μ] t := by
    obtain ⟨t, ht, hst⟩ := hgen (e.symm ⁻¹' (ξ ⁻¹' {i}))
      (e.symm.measurable (hξ (measurableSet_singleton i)))
    refine ⟨e ⁻¹' t, hle _ ⟨t, ht, rfl⟩, ?_⟩
    have := he.quasiMeasurePreserving.preimage_ae_eq hst
    rwa [← Set.preimage_comp, MeasurableEquiv.symm_comp_self, Set.preimage_id] at this
  choose t ht hst using hae
  have hm : (⨆ N, ℱ N) ≤ mX := iSup_le fun N ↦ ℱ.le N
  have hp (i : ι) : (t i).indicator (1 : X → ℝ) =ᵐ[μ] condAtomProb μ (⨆ N, ℱ N) ξ i := by
    have h1 : condAtomProb μ (⨆ N, ℱ N) ξ i =ᵐ[μ] μ[(t i).indicator 1 | ⨆ N, ℱ N] :=
      condAtomProb_def μ _ ξ i ▸ condExp_congr_ae (indicator_ae_eq_of_ae_eq_set (hst i))
    rw [condExp_of_stronglyMeasurable hm (stronglyMeasurable_one.indicator (ht i))
      ((integrable_const 1).indicator (hm _ (ht i)))] at h1
    exact h1.symm
  rw [condExpCountablePartitionEntropy_congr hp]
  symm
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  refine tsum_eq_zero_iff.2 fun i ↦ ?_
  by_cases hx : x ∈ t i <;> simp [hx]

/-- **Invertible systems with a one-sided generator have zero entropy.** Let `e : X ≃ᵐ X`
preserve a probability measure `μ`, and let `ξ` be a measurable countable label of finite entropy
whose labels `ξ ∘ e^[k]`, `k : ℕ`, generate the σ-algebra of `X` modulo `μ`-null sets. Then
`h_μ(e) = 0` (Sarig 2023, proof of Proposition 4.7). -/
theorem measureEntropy_eq_zero_of_generator (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    {ξ : X → ι} (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (e^[k] x)) ‹_›] t ∧ s =ᵐ[μ] t) :
    measureEntropy μ e = 0 := by
  rw [measureEntropy_eq_partitionEntropyRate_of_generator he hξ hH hgen]
  refine le_antisymm (ge_of_tendsto
    (tendsto_conditionalPartitionEntropy_iteratedPartitionLabel_comp_of_generator e he hξ hH hgen)
    (Eventually.of_forall fun N ↦
      partitionEntropyRate_le_conditionalPartitionEntropy_comp he hξ hH N)) (by simp)

end TauCeti
