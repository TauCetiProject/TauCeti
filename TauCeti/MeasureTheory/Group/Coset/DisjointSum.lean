/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.GroupTheory.DoubleCoset.RightCoset
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Sums over distinct cosets and Lebesgue integral bounds

Let `H` and `K` be subgroups of a group `G`, and `μ` a measure on `G` such that `K` is
`μ`-null-measurable, `μ` is supported almost everywhere on `H`, and right multiplication by each
element of `H` is `μ`-measure-preserving. If `I` is left-invariant under `H ⊓ K` and the elements
`l θ` lie in a single right coset `H * l₀` of `H` and in distinct right cosets of `K`, then
`μ K * ∑' θ, I (l θ) ≤ ∫⁻ g, I (g * l₀) ∂μ`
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
open scoped ENNReal Pointwise

namespace Subgroup

/-- If `K` is `μ`-null-measurable, `μ` is a measure on `G` supported almost everywhere on `H` such
that right multiplication by each element of `H` is `μ`-measure-preserving, `I : G → ℝ≥0∞` is
left-invariant under `H ⊓ K`, and `l : ι → G` lies in a single right `H`-coset `H * l₀` and in
distinct right `K`-cosets, then `μ K * ∑' θ, I (l θ)` is at most `∫⁻ g, I (g * l₀) ∂μ`. Neither
countability of `ι` nor measurability of `I` is needed. -/
theorem measure_mul_tsum_le_lintegral_mul_right {G ι : Type*} [Group G] [MeasurableSpace G]
    (K H : Subgroup G) (μ : Measure G) (hK : NullMeasurableSet (K : Set G) μ)
    (hμ_right : ∀ h ∈ H, MeasurePreserving (· * h) μ μ) (hμ_ae : ∀ᵐ g ∂μ, g ∈ H) {I : G → ℝ≥0∞}
    (hI : ∀ k ∈ H ⊓ K, ∀ g, I (k * g) = I g) {l₀ : G} {l : ι → G}
    (hlH : ∀ θ, l₀ * (l θ)⁻¹ ∈ H) (h_sep : ∀ θ θ', l θ * (l θ')⁻¹ ∈ K → θ = θ') :
    μ K * ∑' θ, I (l θ) ≤ ∫⁻ g, I (g * l₀) ∂μ := by
  rw [mul_comm]
  have hpre (θ : ι) : (fun g ↦ g * (l₀ * (l θ)⁻¹)) ⁻¹' (K : Set G) =
      (· * l₀) ⁻¹' (MulOpposite.op (l θ) • (K : Set G)) := by
    ext g
    simp [mem_rightCoset_iff, mul_assoc]
  refine tsum_mul_measure_le_lintegral_of_measurePreserving (T := fun θ g ↦ g * (l₀ * (l θ)⁻¹))
    (fun θ ↦ hμ_right _ (hlH θ)) hK
    (fun θ θ' hne ↦ by
      simp only [Function.onFun, hpre]
      exact ((K.pairwise_disjoint_rightCoset h_sep hne).preimage (· * l₀)).aedisjoint)
    fun θ ↦ hμ_ae.mono fun g hg hθ ↦ ?_
  simpa [mul_assoc] using (hI _ ⟨H.mul_mem hg (hlH θ), hθ⟩ (l θ)).ge

end Subgroup
