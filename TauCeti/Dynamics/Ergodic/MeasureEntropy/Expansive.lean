/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.Dynamics.Expansive
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.MeasureTheory.Constructions.Polish.SeparatesPoints
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Small generating partitions for expansive dynamics

For expansive dynamics on a standard Borel space, a countable measurable label whose fibers have
pairwise distances at most an expansivity constant generates the original σ-algebra exactly. The
itinerary map is injective by expansiveness. The theorem
`TauCeti.measurableSpace_eq_iSup_comap_of_separatesPoints` turns this separation into exact
generation using Mathlib's `Measurable.measurableEmbedding`. The entropy formulas then follow from
`TauCeti.measureEntropy_eq_partitionEntropyRate_of_generator` and
`TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator`.

* `TauCeti.IsPositivelyExpansive.iSup_comap_iterate_eq`: generation by forward labels.
* `TauCeti.IsExpansive.iSup_comap_zpow_eq`: generation by the labels at all integer times.
* `TauCeti.IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate` and
  `TauCeti.IsExpansive.measureEntropy_eq_partitionEntropyRate`: the entropy formulas for
  countable labels of finite entropy and invariant probability measures.
  The corollaries with suffix `_of_finite` apply to finite labels.
* `TauCeti.IsPositivelyExpansive.natCast_mul_measureEntropy_le_countablePartitionEntropy` and
  `TauCeti.IsExpansive.natCast_mul_measureEntropy_le_countablePartitionEntropy`: if the fibers of
  a label stay within the expansivity constant for `n` steps, then `n * h_μ(T) ≤ H_μ(ξ)`, since the
  label generates for `T^n` if `n > 0`. This compares entropy with partitions adapted to Bowen
  balls.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace ι]

variable [PseudoMetricSpace X] {δ : ℝ}

/-- Let `T` be a measurable, positively expansive map of a standard Borel space. A measurable label
in a countably separated space whose fibers have pairwise distances at most the constant of positive
expansiveness is a one-sided generator of the full σ-algebra. -/
theorem IsPositivelyExpansive.iSup_comap_iterate_eq [MeasurableSpace.CountablySeparated ι]
    {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : Measurable T) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) inferInstance) = mX := by
  symm
  exact measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℕ ↦ ι)
    (fun k ↦ hξ.comp (hT.iterate k))
    (fun _ _ hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (hxy k))

/-- Let `e` be an expansive measurable equivalence of a standard Borel space. A measurable label in
a countably separated space whose fibers have pairwise distances at most the expansivity constant is
a two-sided generator of the full σ-algebra. -/
theorem IsExpansive.iSup_comap_zpow_eq [MeasurableSpace.CountablySeparated ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) {ξ : X → ι} (hξ : Measurable ξ)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    (⨆ k : ℤ, MeasurableSpace.comap (fun x ↦ ξ ((e.toEquiv ^ k) x)) inferInstance) = mX := by
  symm
  exact measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℤ ↦ ι)
    (fun k ↦ hξ.comp (e.measurable_toEquiv_zpow k))
    (fun _ _ hxy ↦ h.eq_of_forall_dist_le fun k ↦ hsmall _ _ (hxy k))

variable [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For a positively expansive map and an invariant probability measure, a measurable countable
label of finite entropy whose fibers have pairwise distances at most the expansivity constant
computes Kolmogorov–Sinai entropy. -/
theorem IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate [Countable ι] {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ T = partitionEntropyRate μ T ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_generator hT hξ hH fun s hs ↦
    ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_iterate_eq hT.measurable hξ hsmall]

/-- For an expansive measurable equivalence and an invariant probability measure, a measurable
countable label of finite entropy whose fibers have pairwise distances at most the expansivity
constant computes entropy. -/
theorem IsExpansive.measureEntropy_eq_partitionEntropyRate [Countable ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ e = partitionEntropyRate μ e ξ := by
  refine measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator e he hξ hH fun s hs ↦
    ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rwa [h.iSup_comap_zpow_eq hξ hsmall]

/-- A measurable finite label whose fibers have pairwise distances at most the expansivity constant
computes the entropy of a positively expansive map for an invariant probability measure. -/
theorem IsPositivelyExpansive.measureEntropy_eq_partitionEntropyRate_of_finite
    [Finite ι] {T : X → X}
    (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ T = partitionEntropyRate μ T ξ :=
  h.measureEntropy_eq_partitionEntropyRate hT hξ (countablePartitionEntropy_ne_top μ ξ) hsmall

/-- A measurable finite label whose fibers have pairwise distances at most the expansivity constant
computes the entropy of an expansive measurable equivalence for an invariant probability measure. -/
theorem IsExpansive.measureEntropy_eq_partitionEntropyRate_of_finite [Finite ι] {e : X ≃ᵐ X}
    (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) (hsmall : ∀ x y, ξ x = ξ y → dist x y ≤ δ) :
    measureEntropy μ e = partitionEntropyRate μ e ξ :=
  h.measureEntropy_eq_partitionEntropyRate he hξ (countablePartitionEntropy_ne_top μ ξ) hsmall

/-- **Entropy bound from a label that is small for `n` steps.** For a positively expansive map `T`
and an invariant probability `μ`, let `ξ` be a measurable countable label whose fibers stay within
the expansivity constant during the times `0, …, n - 1`. Then `n * h_μ(T) ≤ H_μ(ξ)`: for
`n > 0` the label generates for `T^n`, whose entropy is `n * h_μ(T)`. -/
theorem IsPositivelyExpansive.natCast_mul_measureEntropy_le_countablePartitionEntropy [Countable ι]
    {T : X → X} (h : IsPositivelyExpansive T δ) (hT : MeasurePreserving T μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) {n : ℕ}
    (hsmall : ∀ x y, ξ x = ξ y → ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ δ) :
    n * measureEntropy μ T ≤ countablePartitionEntropy μ ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases eq_or_ne (countablePartitionEntropy μ ξ) ∞ with hH | hH
  · simp [hH]
  have hgen : mX = ⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[n]^[k] x)) inferInstance := by
    refine measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℕ ↦ ι)
      (fun k ↦ hξ.comp ((hT.measurable.iterate n).iterate k)) fun x y hxy ↦
        h.eq_of_forall_dist_le fun m ↦ ?_
    -- Write `m = m % n + n * (m / n)`; the label at time `n * (m / n)` controls `n` steps.
    have := hsmall _ _ (hxy (m / n)) (m % n) (m.mod_lt hn)
    rwa [← iterate_mul, ← iterate_add_apply, ← iterate_add_apply, m.mod_add_div] at this
  calc (n : ℝ≥0∞) * measureEntropy μ T = measureEntropy μ T^[n] :=
        (measureEntropy_iterate hT n).symm
    _ = partitionEntropyRate μ T^[n] ξ :=
        measureEntropy_eq_partitionEntropyRate_of_generator (hT.iterate n) hξ hH fun s hs ↦
          ⟨s, by rwa [← hgen], Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
    _ ≤ countablePartitionEntropy μ ξ := partitionEntropyRate_le μ T^[n] ξ

/-- **Entropy bound from a label that is small for `n` steps.** For an expansive measurable
equivalence `e` and an invariant probability `μ`, let `ξ` be a measurable countable label whose
fibers stay within the expansivity constant during the times `0, …, n - 1`. Then
`n * h_μ(e) ≤ H_μ(ξ)`: for `n > 0` the label generates for `e^n`, whose entropy is `n * h_μ(e)`.
For `n = 0` the left side is `0`, and the label need not generate. -/
theorem IsExpansive.natCast_mul_measureEntropy_le_countablePartitionEntropy [Countable ι]
    {e : X ≃ᵐ X} (h : IsExpansive e.toEquiv δ) (he : MeasurePreserving e μ μ) {ξ : X → ι}
    (hξ : Measurable ξ) {n : ℕ}
    (hsmall : ∀ x y, ξ x = ξ y → ∀ k < n, dist (e^[k] x) (e^[k] y) ≤ δ) :
    n * measureEntropy μ e ≤ countablePartitionEntropy μ ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases eq_or_ne (countablePartitionEntropy μ ξ) ∞ with hH | hH
  · simp [hH]
  -- The `n`-th power of `e`, as a measurable equivalence.
  let e' : X ≃ᵐ X :=
    { toEquiv := e.toEquiv ^ n
      measurable_toFun := by simpa only [zpow_natCast] using e.measurable_toEquiv_zpow n
      measurable_invFun := by
        simpa only [zpow_neg, zpow_natCast, Equiv.Perm.inv_def] using
          e.measurable_toEquiv_zpow (-n) }
  have he'_pow : e'.toEquiv = e.toEquiv ^ n := rfl
  have hcoe : ⇑e' = e^[n] := by
    rw [← MeasurableEquiv.coe_toEquiv, he'_pow, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
  have he' : MeasurePreserving e' μ μ := hcoe ▸ he.iterate n
  have hgen : mX = ⨆ k : ℤ, MeasurableSpace.comap (fun x ↦ ξ ((e'.toEquiv ^ k) x)) ‹_› := by
    refine measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℤ ↦ ι)
      (fun k ↦ hξ.comp (e'.measurable_toEquiv_zpow k)) fun x y hxy ↦ h.eq_of_forall_dist_le ?_
    intro m
    -- Write `m = n * q + r` with `0 ≤ r < n`; the label at time `n * q` controls times up to `n`.
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hr₀ : 0 ≤ m % n := Int.emod_nonneg m hn'.ne'
    have hrn : (m % n).toNat < n := by
      have := Int.emod_lt_of_pos m hn'
      omega
    have hr : (((m % n).toNat : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg hr₀
    have hpow : e.toEquiv ^ m = e.toEquiv ^ (m % n).toNat * e'.toEquiv ^ (m / n) := by
      simp only [he'_pow, ← zpow_natCast, ← zpow_mul, ← zpow_add, hr, Int.emod_add_mul_ediv]
    rw [hpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_pow]
    exact hsmall _ _ (hxy (m / n)) _ hrn
  calc (n : ℝ≥0∞) * measureEntropy μ e = measureEntropy μ e' := by
        rw [hcoe, measureEntropy_iterate he]
    _ = partitionEntropyRate μ e' ξ :=
        measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator e' he' hξ hH fun s hs ↦
          ⟨s, by rwa [← hgen], Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
    _ ≤ countablePartitionEntropy μ ξ := partitionEntropyRate_le μ e' ξ

end TauCeti
