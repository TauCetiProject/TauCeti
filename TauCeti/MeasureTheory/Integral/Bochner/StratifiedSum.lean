/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.Constructions

/-!
# Fiber-stratified Bochner integrals of infinite sums

Given an index type `ι`, a classifying map `χ : ι → α`, and a family of functions `K : ι → X → E`,
this file packages the analytic decomposition of a Bochner integral `∫ x, ∑' i, K i x ∂μ` into a
convergent series of fiber integrals `∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` over `a : α` (for instance,
grouping rational elements `γ` of an algebraic group by their characteristic polynomial).

## Main results

* `MeasureTheory.integral_tsum_preimage_coe_finset`: decomposition of the Bochner integral over a
  finite union of fibers `χ ⁻¹' F` (`F : Finset α`) into the finite sum of fiber integrals.
* `MeasureTheory.hasSum_integral_tsum_fiberwise`: on an arbitrary measure space `(X, μ)` with a
  countable target `α` and a real Banach space `E`, if `i ↦ K i x` is a.e. summable, each fiber
  sum is a.e. strongly measurable, and the finite partial sums over `F : Finset α` are uniformly
  dominated a.e. by an integrable function `g : X → ℝ`, then
  `HasSum (fun a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ)`.
* `MeasureTheory.integral_tsum_preimage_eq_zero_of_ae`: a.e. vanishing of the Bochner integral
  over `χ ⁻¹' S` for an arbitrary subset `S : Set α`.

## Provenance

Adapted from `New.Space.geometricSide_coe_finset`, `New.Space.hasSum_geometricSide`, and
`New.Space.geometricSide_singleton_eq_zero_of_forall` in
`src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from adelic unitary groups and characteristic polynomials to an arbitrary classifying map
`χ : ι → α`, arbitrary measure space `(X, μ)` with integrable dominating bound, and arbitrary real
Banach space `E`.
-/

public section

open Filter Topology

namespace MeasureTheory

section Bochner

variable {ι α X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace X] {μ : Measure X}

/-- For a finite set `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ K i x` is a.e. summable and
each fiber sum `x ↦ ∑' i : χ ⁻¹' {a}, K i x` is integrable for `a ∈ F`, the Bochner integral over
`χ ⁻¹' F` equals the sum over `a ∈ F` of the fiber integrals. -/
theorem integral_tsum_preimage_coe_finset {χ : ι → α} {K : ι → X → E} (F : Finset α)
    (hs : ∀ᵐ x ∂μ, ∀ a ∈ F, Summable fun i : χ ⁻¹' {a} ↦ K i x)
    (hint : ∀ a ∈ F, Integrable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ) :
    ∫ x, ∑' i : χ ⁻¹' (F : Set α), K i x ∂μ = ∑ a ∈ F, ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ := by
  rw [← integral_finsetSum F hint]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  exact tsum_preimage_coe_finset (f := fun i ↦ K i x) F hx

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
    HasSum (fun a : α ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ) := by
  have hsing_int (a : α) : Integrable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ :=
    hg.mono' (hmeas a) (by simpa using hbound {a})
  have hlim : Tendsto (fun F : Finset α ↦ ∫ x, ∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x ∂μ) atTop
      (𝓝 (∫ x, ∑' i, K i x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence g
      (.of_forall fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun a _ ↦ hmeas a)
      (.of_forall hbound) hg
      (by filter_upwards [hs] with x hx; exact hx.hasSum.tsum_fiberwise χ)
  exact hlim.congr fun F ↦ integral_finsetSum F fun a _ ↦ hsing_int a

/-- If for a.e. `x`, `K i x = 0` for every index `i` with `χ i ∈ S`, then the Bochner integral of
`x ↦ ∑' i : χ ⁻¹' S, K i x` vanishes. -/
theorem integral_tsum_preimage_eq_zero_of_ae {χ : ι → α} {K : ι → X → E} {S : Set α}
    (hzero : ∀ᵐ x ∂μ, ∀ i, χ i ∈ S → K i x = 0) :
    ∫ x, ∑' i : χ ⁻¹' S, K i x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero] with x hx
  simp [show (fun i : χ ⁻¹' S ↦ K i x) = fun _ ↦ 0 from funext fun i ↦ hx i i.property]

end Bochner

end MeasureTheory
