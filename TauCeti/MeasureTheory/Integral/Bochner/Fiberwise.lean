/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Fiberwise Bochner integration of infinite sums

Applying `TauCeti.hasSum_integral_of_dominated_partialSums` to the fiber sums
`a ↦ ∑' i : χ ⁻¹' {a}, K i x` of an a.e. summable family `K : ι → X → E` along a classifying map
`χ : ι → α` yields the fiberwise decomposition of a Bochner integral `∫ x, ∑' i, K i x ∂μ` into
`∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` (for instance, grouping rational elements `γ` of an algebraic
group by their characteristic polynomial).

## Main results

* `MeasureTheory.integral_tsum_preimage_fiberwise`: decomposition of the Bochner integral of the
  infinite sum over the indices in `χ ⁻¹' F` (`F : Finset α`) into the finite sum of fiber
  integrals.
* `MeasureTheory.hasSum_integral_tsum_fiberwise`: on an arbitrary measure space `(X, μ)` with a
  countable target `α` and a real Banach space `E`, if `i ↦ K i x` is a.e. summable, each fiber
  sum is a.e. strongly measurable, and the finite partial sums over `F : Finset α` are uniformly
  dominated a.e. by an integrable function `g : X → ℝ`, then
  `HasSum (fun a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ)`.
* `MeasureTheory.hasSum_integral_tsum_fiberwise_of_lintegral_tsum_enorm_ne_top`: the same conclusion
  for countably many a.e. strongly measurable `K i` such that the sum of the norms has finite
  integral.

## Provenance

Adapted from `New.Space.geometricSide_coe_finset` and `New.Space.hasSum_geometricSide` in
`src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from adelic unitary groups and characteristic polynomials to an arbitrary classifying map
`χ : ι → α`, arbitrary measure space `(X, μ)` with integrable dominating bound, and arbitrary real
normed / Banach space `E`.
-/

public section

open Filter Topology

namespace MeasureTheory

section Bochner

variable {ι α X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace X] {μ : Measure X}

/-- For a finite set `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ K i x` is a.e. summable and
each fiber sum `x ↦ ∑' i : χ ⁻¹' {a}, K i x` is integrable for `a ∈ F`, the integral
`∫ x, ∑' i : χ ⁻¹' (F : Set α), K i x ∂μ` of the sum over the indices in `χ ⁻¹' F` equals the sum
over `a ∈ F` of the fiber integrals. -/
theorem integral_tsum_preimage_fiberwise {χ : ι → α} {K : ι → X → E} (F : Finset α)
    (hs : ∀ᵐ x ∂μ, ∀ a ∈ F, Summable fun i : χ ⁻¹' {a} ↦ K i x)
    (hint : ∀ a ∈ F, Integrable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ) :
    ∫ x, ∑' i : χ ⁻¹' (F : Set α), K i x ∂μ = ∑ a ∈ F, ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ := by
  rw [← integral_finsetSum F hint]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  exact F.tsum_preimage_fiberwise (f := fun i ↦ K i x) hx

/-- **Fiberwise decomposition of a Bochner integral of an infinite sum.** On a measure space
`(X, μ)` with a countable target `α` and a real Banach space `E`, if `i ↦ K i x` is a.e. summable,
each fiber sum `x ↦ ∑' i : χ ⁻¹' {a}, K i x` is a.e. strongly measurable, and the finite partial
sums `x ↦ ∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x` are uniformly dominated a.e. by an integrable function
`g : X → ℝ`, then the fiber integrals `a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` sum to
`∫ x, ∑' i, K i x ∂μ`. -/
theorem hasSum_integral_tsum_fiberwise [CompleteSpace E] [Countable α] {χ : ι → α} {K : ι → X → E}
    (hs : ∀ᵐ x ∂μ, Summable fun i ↦ K i x)
    (hmeas : ∀ a : α, AEStronglyMeasurable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ)
    {g : X → ℝ} (hg : Integrable g μ)
    (hbound : ∀ F : Finset α, ∀ᵐ x ∂μ, ‖∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x‖ ≤ g x) :
    HasSum (fun a : α ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ) :=
  TauCeti.hasSum_integral_of_dominated_partialSums hmeas hg hbound <| by
    filter_upwards [hs] with x hx
    exact hx.hasSum.tsum_fiberwise χ

/-- **Fiberwise decomposition under absolute convergence.** If the sum of the norms of countably
many a.e. strongly measurable functions `K i` has finite integral, then the fiber integrals
`a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` along any map `χ : ι → α` sum to `∫ x, ∑' i, K i x ∂μ`. -/
theorem hasSum_integral_tsum_fiberwise_of_lintegral_tsum_enorm_ne_top [Countable ι] (χ : ι → α)
    {K : ι → X → E} (hK : ∀ i, AEStronglyMeasurable (K i) μ)
    (h_fin : ∫⁻ x, ∑' i, ‖K i x‖ₑ ∂μ ≠ ⊤) :
    HasSum (fun a : α ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  refine ((hasSum_integral_of_lintegral_tsum_enorm_ne_top hK h_fin).tsum_fiberwise χ).congr_fun
    fun a ↦ ?_
  have h_fiber : ∫⁻ x, ∑' i : χ ⁻¹' {a}, ‖K i x‖ₑ ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top h_fin <| lintegral_mono fun x ↦
      tsum_comp_le_tsum_of_injective Subtype.val_injective fun i ↦ ‖K i x‖ₑ
  exact (hasSum_integral_of_lintegral_tsum_enorm_ne_top
    (fun i : χ ⁻¹' {a} ↦ hK i) h_fiber).tsum_eq.symm

end Bochner

end MeasureTheory
