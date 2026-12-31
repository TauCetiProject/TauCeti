/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Group.LIntegral

/-!
# Sums over distinct cosets and Lebesgue integral bounds

Let `H` and `K` be subgroups of a group `G`, and `μ` a measure on `G` that is supported almost
everywhere on `H` and invariant under right multiplication by the elements of `H`. If `I` is
left-invariant under `H ⊓ K` and the elements `l θ` lie in a single right coset `H * l₀` of `H` and
in distinct right cosets of `K`, then `μ K * ∑' θ, I (l θ) ≤ ∫⁻ g, I (g * l₀) ∂μ`
(`Subgroup.measure_mul_tsum_le_lintegral_mul_right`). The sets `{g | g * l₀ ∈ K * l θ}` are pairwise
disjoint of measure `μ K`, and `g ↦ I (g * l₀)` is almost everywhere equal to `I (l θ)` on each.

## Provenance

Adapted from
`New.Floors.IntegralPlace.IsLargeLatticeData.sum_headSumNormSq_le_fiberPairing` in
`grh/src/New/Spanning/Frames/TopFloor.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PlaceData` / `besselH` /
`congruenceSubgroup` to arbitrary groups, subgroups, and right-invariant measures.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Subgroup

/-- If `μ` is a measure on `G` supported almost everywhere on `H` and right-invariant under `H`,
`I : G → ℝ≥0∞` is left-invariant under `H ⊓ K`, and `l : ι → G` lies in a single right `H`-coset
`H * l₀` and in distinct right `K`-cosets, then `μ K * ∑' θ, I (l θ)` is at most
`∫⁻ g, I (g * l₀) ∂μ`. Neither countability of `ι` nor measurability of `I` is needed. -/
theorem measure_mul_tsum_le_lintegral_mul_right {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (K H : Subgroup G) (μ : Measure G) (hK : NullMeasurableSet (K : Set G) μ)
    (hμ_right : ∀ h ∈ H, μ.map (· * h) = μ) (hμ_ae : ∀ᵐ g ∂μ, g ∈ H) {I : G → ℝ≥0∞}
    (hI : ∀ k ∈ H ⊓ K, ∀ g, I (k * g) = I g) {l₀ : G} {l : ι → G}
    (hlH : ∀ θ, l₀ * (l θ)⁻¹ ∈ H) (h_sep : ∀ θ θ', l θ * (l θ')⁻¹ ∈ K → θ = θ') :
    μ K * ∑' θ, I (l θ) ≤ ∫⁻ g, I (g * l₀) ∂μ := by
  rw [mul_comm]
  refine tsum_mul_measure_le_lintegral_of_measurePreserving (T := fun θ g ↦ g * (l₀ * (l θ)⁻¹))
    (fun θ ↦ ⟨measurable_mul_const _, hμ_right _ (hlH θ)⟩) hK
    (fun θ θ' hne ↦ Set.disjoint_left.2 fun g hθ hθ' ↦ hne (h_sep θ θ' ?_))
    fun θ ↦ hμ_ae.mono fun g hg hθ ↦ ?_
  · simpa [mul_assoc] using K.mul_mem (K.inv_mem hθ) hθ'
  · simpa [mul_assoc] using (hI _ ⟨H.mul_mem hg (hlH θ), hθ⟩ (l θ)).ge

end Subgroup
