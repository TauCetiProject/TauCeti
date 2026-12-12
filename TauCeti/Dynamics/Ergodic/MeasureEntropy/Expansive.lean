/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.Dynamics.Expansive
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.Polish.SeparatesPoints

/-!
# Small generating partitions for expansive dynamics

For expansive dynamics, a countable measurable label whose fibers have pairwise distances at
most an expansivity constant generates the original σ-algebra exactly. The itinerary map is
injective by expansiveness. The theorem `TauCeti.measurableSpace_eq_iSup_comap_of_separatesPoints`
turns this separation into exact generation using Mathlib's `Measurable.measurableEmbedding`.
The entropy formulas then follow from `TauCeti.measureEntropy_eq_partitionEntropyRate_of_generator`
and `TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator`.

* `TauCeti.IsPositivelyExpansive.iSup_comap_iterate_eq`: generation by forward labels.
* `TauCeti.IsExpansive.iSup_comap_zpow_eq`: generation by the labels at all integer times.
* `TauCeti.IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate` and
  `TauCeti.IsExpansive.measureEntropy_eq_partitionEntropyRate`: the entropy formulas for
  countable labels of finite entropy and invariant probability measures.
  The corollaries with suffix `_of_finite` apply to finite labels.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace ι]

variable [PseudoMetricSpace X] {δ : ℝ}

/-- A measurable label in a countably separated space whose fibers have pairwise distances
at most a positive expansivity constant is a one-sided generator of the full σ-algebra. -/
theorem IsPositivelyExpansive.iSup_comap_iterate_eq [MeasurableSpace.CountablySeparated ι]
    {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : Measurable T) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) inferInstance) = mX := by
  symm
  exact measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℕ ↦ ι)
    (fun k ↦ hξ.comp (hT.iterate k))
    (fun _ _ hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (hxy k))

/-- A measurable label in a countably separated space whose fibers have pairwise distances
at most an expansivity constant is a two-sided generator of the full σ-algebra. -/
theorem IsExpansive.iSup_comap_zpow_eq [MeasurableSpace.CountablySeparated ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℤ, MeasurableSpace.comap (fun x ↦ ξ ((e.toEquiv ^ k) x)) inferInstance) = mX := by
  have hem (k : ℤ) : Measurable (fun x ↦ (e.toEquiv ^ k) x) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa [Equiv.Perm.coe_pow] using e.measurable.iterate n
    · simpa [zpow_neg, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def] using
        e.symm.measurable.iterate n
  symm
  exact measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℤ ↦ ι)
    (fun k ↦ hξ.comp (hem k))
    (fun _ _ hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (hxy k))

variable [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For a positively expansive map, a measurable countable label of finite entropy whose fibers
have pairwise distances at most the expansivity constant computes Kolmogorov–Sinai entropy. -/
theorem IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate [Countable ι] {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ T = partitionEntropyRate μ T ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_generator hT hξ hH fun s hs ↦
    ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_iterate_eq hT.measurable hξ hsmall]

/-- For an expansive measurable equivalence, a measurable countable label of finite entropy
whose fibers have pairwise distances at most the expansivity constant computes entropy. -/
theorem IsExpansive.measureEntropy_eq_partitionEntropyRate [Countable ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ e = partitionEntropyRate μ e ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator e he hξ hH fun s hs ↦
    ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_zpow_eq hξ hsmall]

/-- A finite small-fiber label computes the entropy of a positively expansive map. -/
theorem IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate_of_finite
    [Finite ι] {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ T = partitionEntropyRate μ T ξ :=
  h.measureEntropy_eq_partitionEntropyRate hT hξ (countablePartitionEntropy_ne_top μ ξ) hsmall

/-- A finite small-fiber label computes the entropy of an expansive measurable equivalence. -/
theorem IsExpansive.measureEntropy_eq_partitionEntropyRate_of_finite [Finite ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ e = partitionEntropyRate μ e ξ :=
  h.measureEntropy_eq_partitionEntropyRate he hξ (countablePartitionEntropy_ne_top μ ξ) hsmall

end TauCeti
