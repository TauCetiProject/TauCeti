/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Disjoint coset sums and Lebesgue integral bounds

This file collects two general group-theoretic estimates for families of elements lying in distinct
cosets of a subgroup `K : Subgroup G`:

* `Subgroup.sum_indicator_mul_le_of_inv_mul_mem`: if `β : ι → G` represents distinct left cosets of
  `K`, then at most one translate `g * β θ` lies in `K`, so the sum of the indicators of `K`
  weighted by `c θ ≤ b` is at most `b`.
* `Subgroup.mul_sum_le_lintegral_of_leftInvariant`: if `μ` is a measure on `G` supported almost
  everywhere on a subgroup `H` and right-invariant under `H`, `I : G → ℝ≥0∞` is left-invariant
  under `H ⊓ K`, and `l : ι → G` lies in a single left `H`-coset `H * l₀` and in distinct right
  `K`-cosets, then `μ K * ∑ θ : ι, I (l θ) ≤ ∫⁻ g : G, I (g * l₀) ∂μ`.

## Provenance

Adapted from `New.Floors.sum_indicator_mul_le_of_inv_mul_mem` and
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

/-- If `β : ι → G` represents distinct left cosets of a subgroup `K`, then at most one `g * β θ`
lies in `K`. Hence if `0 ≤ b` and `c θ ≤ b` whenever `g * β θ ∈ K`, the sum of the `K`-indicators
evaluated at `g * β θ` is at most `b`. -/
theorem sum_indicator_mul_le_of_inv_mul_mem {G ι M : Type*} [Group G] [Fintype ι]
    [AddCommMonoid M] [Preorder M] (K : Subgroup G) {β : ι → G}
    (h_sep : ∀ θ θ' : ι, (β θ)⁻¹ * β θ' ∈ K → θ = θ') {g : G} {c : ι → M} {b : M}
    (hb : 0 ≤ b) (h_le : ∀ θ : ι, g * β θ ∈ K → c θ ≤ b) :
    ∑ θ : ι, (K : Set G).indicator (fun _ : G ↦ c θ) (g * β θ) ≤ b := by
  by_cases h_mem : ∃ θ : ι, g * β θ ∈ K
  · obtain ⟨θ, hθ⟩ := h_mem
    have h_other (θ' : ι) (hθ' : θ' ≠ θ) : g * β θ' ∉ K := fun h_mem' ↦
      hθ' (h_sep θ' θ (by simpa [mul_assoc] using mul_mem (inv_mem h_mem') hθ))
    rw [Fintype.sum_eq_single θ fun θ' hθ' ↦ Set.indicator_of_notMem (h_other θ' hθ') _,
      Set.indicator_of_mem hθ]
    exact h_le θ hθ
  · simp only [Set.indicator_of_notMem (not_exists.mp h_mem _), Finset.sum_const_zero]
    exact hb

/-- If `μ` is a measure on `G` supported almost everywhere on `H` and right-invariant under `H`,
`I : G → ℝ≥0∞` is left-invariant under `H ⊓ K`, and `l : ι → G` lies in a single left `H`-coset
`H * l₀` and in distinct right `K`-cosets, then `μ K * ∑ θ : ι, I (l θ)` is bounded by
`∫⁻ g : G, I (g * l₀) ∂μ`. -/
theorem mul_sum_le_lintegral_of_leftInvariant {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Fintype ι] (K H : Subgroup G) (μ : Measure G)
    (hK : MeasurableSet (K : Set G)) (hμ_right : ∀ h ∈ H, μ.map (· * h) = μ)
    (hμ_ae : ∀ᵐ g : G ∂μ, g ∈ H) {I : G → ℝ≥0∞}
    (hI : ∀ k ∈ H ⊓ K, ∀ g : G, I (k * g) = I g) {l₀ : G} {l : ι → G}
    (hlH : ∀ θ : ι, l₀ * (l θ)⁻¹ ∈ H)
    (h_sep : ∀ θ θ' : ι, l θ * (l θ')⁻¹ ∈ K → θ = θ') :
    μ K * ∑ θ : ι, I (l θ) ≤ ∫⁻ g : G, I (g * l₀) ∂μ := by
  let β (θ : ι) : G := l₀ * (l θ)⁻¹
  have h_ind (θ : ι) :
      ∫⁻ g : G, (K : Set G).indicator (fun _ : G ↦ I (l θ)) (g * β θ) ∂μ = I (l θ) * μ K := by
    rw [← lintegral_map (measurable_const.indicator hK) (measurable_mul_const (β θ)),
      hμ_right (β θ) (hlH θ), lintegral_indicator_const hK]
  have hβ_sep (θ θ' : ι) (h : (β θ)⁻¹ * β θ' ∈ K) : θ = θ' :=
    h_sep θ θ' (by simpa [β, mul_assoc] using h)
  calc μ K * ∑ θ : ι, I (l θ)
    _ = ∑ θ : ι, ∫⁻ g : G, (K : Set G).indicator (fun _ : G ↦ I (l θ)) (g * β θ) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [h_ind θ, mul_comm]
    _ = ∫⁻ g : G, ∑ θ : ι, (K : Set G).indicator (fun _ : G ↦ I (l θ)) (g * β θ) ∂μ :=
      (lintegral_finsetSum _ fun θ _ ↦
        (measurable_const.indicator hK).comp (measurable_mul_const (β θ))).symm
    _ ≤ ∫⁻ g : G, I (g * l₀) ∂μ := by
      refine lintegral_mono_ae (hμ_ae.mono fun g hg ↦
        K.sum_indicator_mul_le_of_inv_mul_mem hβ_sep zero_le fun θ hθ ↦ le_of_eq ?_)
      have h_arg : g * l₀ = (g * β θ) * l θ := by simp [β, mul_assoc]
      rw [h_arg, hI (g * β θ) ⟨mul_mem hg (hlH θ), hθ⟩ (l θ)]

end Subgroup
