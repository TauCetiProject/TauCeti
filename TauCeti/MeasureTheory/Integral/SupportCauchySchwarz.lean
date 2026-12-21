/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Support-restricted Cauchy–Schwarz bounds for Lebesgue integrals

This file collects two Cauchy–Schwarz inequalities for Lebesgue integrals where the integrand
vanishes outside a set `N` almost everywhere on the support `S` of the measure:

* `TauCeti.sq_lintegral_le_of_ae_support_subset`: if `μ` is supported almost everywhere on `S`,
  `f` vanishes on `S \ N`, `f x ^ 2 ≤ u x * v x` on `S`, and `∫⁻ x in N, u x ∂μ ≤ K`, then
  `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ`.
* `TauCeti.sq_lintegral_le_of_ae_support_subset_one`: the unweighted (`u = 1`) corollary
  `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ` when `μ N ≤ K`.

## Provenance

Adapted from `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le` and
`New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le_of_floorMassLe_one` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from `PlaceData`,
`floorGroup`, and `IsNear` to arbitrary measurable spaces and measures.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Support-restricted weighted Cauchy–Schwarz inequality for Lebesgue integrals: if `μ` is
supported almost everywhere on `S`, `f` vanishes on `S \ N`, `f x ^ 2 ≤ u x * v x` on `S`, and
`∫⁻ x in N, u x ∂μ ≤ K`, then `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ`. -/
theorem sq_lintegral_le_of_ae_support_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S N : Set α} {f u v : α → ℝ≥0∞} {K : ℝ≥0∞}
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hsupp : ∀ x ∈ S, f x ≠ 0 → x ∈ N)
    (hu : AEMeasurable u (μ.restrict N)) (hv : AEMeasurable v (μ.restrict N))
    (h_mass : ∫⁻ x in N, u x ∂μ ≤ K) (h_bound : ∀ x ∈ S, f x ^ 2 ≤ u x * v x) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ := by
  let g : α → ℝ≥0∞ := S.indicator f
  have hfg : ∫⁻ x, f x ∂μ = ∫⁻ x in N, g x ∂μ := by
    have hg_supp : g.support ⊆ N := fun x hx ↦ by
      obtain ⟨hxS, hfx⟩ := Set.indicator_apply_ne_zero.mp hx
      exact hsupp x hxS hfx
    rw [setLIntegral_eq_of_support_subset hg_supp]
    exact lintegral_congr_ae (hμ.mono fun x hx ↦ (Set.indicator_of_mem hx f).symm)
  have hsq : ∀ᵐ x ∂μ.restrict N, g x ^ 2 ≤ u x * v x :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S
      · simpa [g, hx] using h_bound x hx
      · simp [g, hx]
  calc (∫⁻ x, f x ∂μ) ^ 2
    _ = (∫⁻ x in N, g x ∂μ) ^ 2 := by rw [hfg]
    _ ≤ (∫⁻ x in N, u x ∂μ) * ∫⁻ x in N, v x ∂μ :=
      MeasureTheory.sq_lintegral_le hu hv hsq
    _ ≤ K * ∫⁻ x, v x ∂μ :=
      mul_le_mul' h_mass (setLIntegral_le_lintegral N v)

/-- Unweighted (`u = 1`) corollary of `TauCeti.sq_lintegral_le_of_ae_support_subset`: if `μ` is
supported almost everywhere on `S`, `f` vanishes on `S \ N`, and `μ N ≤ K`, then
`(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ`. -/
theorem sq_lintegral_le_of_ae_support_subset_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S N : Set α} {f : α → ℝ≥0∞} {K : ℝ≥0∞}
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hsupp : ∀ x ∈ S, f x ≠ 0 → x ∈ N)
    (hf : AEMeasurable f (μ.restrict N)) (h_mass : μ N ≤ K) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ :=
  sq_lintegral_le_of_ae_support_subset hμ hsupp aemeasurable_const (hf.pow_const 2)
    (by simpa [setLIntegral_one] using h_mass) fun _ _ ↦ (one_mul _).ge

end TauCeti
