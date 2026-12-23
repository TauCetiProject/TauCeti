/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measures determined by one integral

On a second countable locally compact group, a left-invariant measure that is finite on compacts
is a multiple `c • ν` of any Haar measure `ν` (`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`).
Hence it equals `ν` as soon as both give the same nonzero integral to a single function
(`MeasureTheory.Measure.eq_haar_of_integral_eq`). This is how a Haar measure is pinned down by a
normalisation such as `∫ |f| ^ 2 = 1`.

One function also detects Haar measures: a left-invariant measure is a Haar measure as soon as some
continuous function with Lindelöf support is integrable and not almost everywhere zero, for instance
because its integral is nonzero. The support is Lindelöf if it is compact or σ-compact, and always
on a second countable group. Both multiplicative and additive versions are provided.

## Main results

* `MeasureTheory.Measure.eq_haar_of_integral_eq`: a left-invariant measure, finite on compacts,
  that gives a function the same nonzero integral as a Haar measure is that Haar measure. The
  additive version is `MeasureTheory.Measure.eq_addHaar_of_integral_eq`.
* `MeasureTheory.Measure.isHaarMeasure_of_integrable_of_not_ae_eq_zero`: a left-invariant measure
  for which some continuous function with Lindelöf support is integrable and not almost everywhere
  zero is a Haar measure. The additive version is
  `MeasureTheory.Measure.isAddHaarMeasure_of_integrable_of_not_ae_eq_zero`.
* `MeasureTheory.Measure.isHaarMeasure_of_integral_ne_zero`: the special case of a nonzero
  integral. The additive version is `MeasureTheory.Measure.isAddHaarMeasure_of_integral_ne_zero`.

## Provenance

`eq_haar_of_integral_eq` is generalised from `New.addHaar_eq_of_integral_eq_one` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Measure/HaarNormalisation.lean`, which states it for two additive Haar measures
and a real function with integral `1`.
-/

public section

open scoped NNReal

namespace MeasureTheory.Measure

/-- A left-invariant measure for which some continuous function with Lindelöf support is integrable
and not almost everywhere zero is a Haar measure. The support is Lindelöf if it is σ-compact
(`IsSigmaCompact.isLindelof`), and always on a second countable group
(`HereditarilyLindelofSpace.isLindelof`). -/
@[to_additive /-- A left-invariant measure for which some continuous function with Lindelöf support
is integrable and not almost everywhere zero is an additive Haar measure. The support is Lindelöf if
it is σ-compact (`IsSigmaCompact.isLindelof`), and always on a second countable group
(`HereditarilyLindelofSpace.isLindelof`). -/]
theorem isHaarMeasure_of_integrable_of_not_ae_eq_zero {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]
    {μ : Measure G} [μ.IsMulLeftInvariant] {f : G → E} (hf : Continuous f)
    (hfl : IsLindelof (tsupport f)) (hfi : Integrable f μ) (h : ¬f =ᵐ[μ] 0) :
    μ.IsHaarMeasure := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun h0 : f = 0 ↦ h (.of_eq h0)
  obtain ⟨ε, hε, hεx⟩ := exists_between (norm_pos_iff.2 hx)
  refine
    { -- The nonempty open set `{ε < ‖f‖}` has finite measure.
      lt_top_of_isCompact := fun _ hK ↦ measure_lt_top_of_isCompact_of_isMulLeftInvariant _
        (isOpen_lt continuous_const hf.norm) ⟨x, hεx⟩ (hfi.measure_norm_gt_lt_top hε).ne hK
      open_pos := fun U hU ⟨u, hu⟩ hU0 ↦ h ?_ }
  -- Countably many translates of a null open set `U ≠ ∅` would cover `tsupport f`.
  obtain ⟨t, ht, hft⟩ := hfl.elim_countable_subcover (fun g : G ↦ (g * ·) ⁻¹' U)
    (fun g ↦ hU.preimage (continuous_const_mul g))
    fun y _ ↦ Set.mem_iUnion.2 ⟨u * y⁻¹, by simpa using hu⟩
  exact measure_mono_null ((subset_tsupport f).trans hft)
    ((measure_biUnion_null_iff ht).2 fun g _ ↦ by rw [measure_preimage_mul, hU0])

/-- A left-invariant measure that gives a continuous function with Lindelöf support, for instance
with compact support, a nonzero integral is a Haar measure. -/
@[to_additive /-- A left-invariant measure that gives a continuous function with Lindelöf support,
for instance with compact support, a nonzero integral is an additive Haar measure. -/]
theorem isHaarMeasure_of_integral_ne_zero {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure G} [μ.IsMulLeftInvariant] {f : G → E} (hf : Continuous f)
    (hfl : IsLindelof (tsupport f)) (h : ∫ x, f x ∂μ ≠ 0) : μ.IsHaarMeasure :=
  isHaarMeasure_of_integrable_of_not_ae_eq_zero hf hfl (.of_integral_ne_zero h)
    fun h0 ↦ h (integral_eq_zero_of_ae h0)

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A left-invariant measure that is finite on compacts and gives a function `f` the same
nonzero integral as a Haar measure `ν` is equal to `ν`. -/
@[to_additive /-- A left-invariant measure that is finite on compacts and gives a function `f`
the same nonzero integral as an additive Haar measure `ν` is equal to `ν`. -/]
theorem eq_haar_of_integral_eq {μ ν : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [ν.IsHaarMeasure] {f : G → E} (h : ∫ x, f x ∂μ = ∫ x, f x ∂ν)
    (hf : ∫ x, f x ∂ν ≠ 0) : μ = ν := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ≥0, μ = c • ν := ⟨_, μ.isMulLeftInvariant_eq_smul ν⟩
  obtain rfl : c = 1 := by
    rw [integral_smul_nnreal_measure, NNReal.smul_def] at h
    have h_zero : ((c : ℝ) - 1) • ∫ x, f x ∂ν = 0 := by rw [sub_smul, one_smul, h, sub_self]
    simpa [sub_eq_zero] using (smul_eq_zero.1 h_zero).resolve_right hf
  exact one_smul _ ν

end MeasureTheory.Measure
