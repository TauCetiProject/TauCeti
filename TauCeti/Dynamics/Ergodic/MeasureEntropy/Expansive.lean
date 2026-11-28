/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.Dynamics.Expansive
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Small generating partitions for expansive dynamics

For expansive dynamics, a countable measurable label whose fibers have pairwise distances at
most an expansivity constant generates the original σ-algebra exactly. The itinerary map is
injective by expansiveness and is therefore a measurable embedding on a standard Borel space.

* `TauCeti.IsPositivelyExpansive.iSup_comap_iterate_eq`: generation by forward labels.
* `TauCeti.IsExpansive.iSup_comap_zpow_eq`: generation by the labels at all integer times.
* `TauCeti.IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate` and
  `TauCeti.IsExpansive.measureEntropy_eq_partitionEntropyRate`: the entropy formulas for
  finite labels and invariant probability measures.
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {X ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- On a standard Borel space, a countable family of countable labels with an injective joint
label generates the original σ-algebra. -/
private theorem iSup_comap_eq_of_injective_labels {I : Type*} [Countable I] [Countable ι]
    {a : I → X → ι} (ha : ∀ i, Measurable (a i))
    (hinj : Injective fun x i ↦ a i x) :
    (⨆ i, MeasurableSpace.comap (a i) inferInstance) = mX := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let : BorelSpace ι := ⟨borel_eq_top_of_discrete (α := ι) ▸ le_antisymm le_top
    (fun s _ ↦ (Set.to_countable s).measurableSet)⟩
  have he : MeasurableEmbedding (fun x i ↦ a i x) :=
    (measurable_pi_iff.mpr ha).measurableEmbedding hinj
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def] using he.comap_eq

variable [PseudoMetricSpace X] {δ : ℝ}

/-- A countable measurable label whose fibers have pairwise distances at most a positive
expansivity constant is a one-sided generator of the full σ-algebra. -/
theorem IsPositivelyExpansive.iSup_comap_iterate_eq [Countable ι] {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : Measurable T) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) inferInstance) = mX := by
  apply iSup_comap_eq_of_injective_labels (fun k ↦ hξ.comp (hT.iterate k))
  exact fun x y hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (congrFun hxy k)

/-- A countable measurable label whose fibers have pairwise distances at most an
expansivity constant is a two-sided generator of the full σ-algebra. -/
theorem IsExpansive.iSup_comap_zpow_eq [Countable ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℤ, MeasurableSpace.comap (fun x ↦ ξ ((e.toEquiv ^ k) x)) inferInstance) = mX := by
  refine iSup_comap_eq_of_injective_labels (fun k ↦ hξ.comp ?_)
    (fun x y hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (congrFun hxy k))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa [Equiv.Perm.coe_pow] using e.measurable.iterate n
  · simpa [zpow_neg, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def] using
      e.symm.measurable.iterate n

variable {μ : Measure X} [IsProbabilityMeasure μ] [Finite ι]

/-- For a positively expansive map, a measurable finite label whose fibers have pairwise
distances at most the expansivity constant computes Kolmogorov–Sinai entropy. -/
theorem IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ T = partitionEntropyRate μ T ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_generator hT hξ
    (countablePartitionEntropy_ne_top μ ξ) fun s hs ↦
      ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_iterate_eq hT.measurable hξ hsmall]

/-- For an expansive measurable equivalence, a measurable finite label whose fibers have
pairwise distances at most the expansivity constant computes Kolmogorov–Sinai entropy. -/
theorem IsExpansive.measureEntropy_eq_partitionEntropyRate {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ e = partitionEntropyRate μ e ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator e he hξ
    (countablePartitionEntropy_ne_top μ ξ) fun s hs ↦
      ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_zpow_eq hξ hsmall]

end TauCeti
