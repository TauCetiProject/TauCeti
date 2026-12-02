/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Fiber-stratified infinite sums and Bochner integrals

Given an index type `ι`, a classifying map `χ : ι → α`, and a family of functions `K : ι → X → E`,
this file packages the analytic decomposition of a Bochner integral `∫ x, ∑' i, K i x ∂μ` into a
convergent series of fiber integrals `∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` over `a : α` (for instance,
grouping rational elements `γ` of an algebraic group by their characteristic polynomial).

## Main results

* `MeasureTheory.tsum_preimage_eq_of_equiv`: invariance of `∑' i : χ ⁻¹' S, K i x` under a
  `χ`-preserving bijection of `ι`.
* `MeasureTheory.tsum_preimage_coe_finset`, `MeasureTheory.integral_tsum_preimage_coe_finset`:
  decomposition of the restricted sum and its Bochner integral over a finite subset `F : Finset α`
  into the sum over fibers `a ∈ F`.
* `MeasureTheory.hasSum_integral_tsum_fiber`: on an arbitrary measure space `(X, μ)` with a
  countable target `α` and a real Banach space `E`, if `i ↦ K i x` is a.e. summable, each fiber
  sum is a.e. strongly measurable, and the finite partial sums over `F : Finset α` are uniformly
  dominated a.e. by an integrable function `g : X → ℝ`, then
  `HasSum (fun a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ)`.
* `MeasureTheory.integral_tsum_preimage_eq_zero_of_ae`,
  `MeasureTheory.integral_tsum_preimage_eq_of_measurePreserving`: a.e. vanishing on an arbitrary
  subset `S : Set α` and invariance under measure-preserving measurable embeddings.

## Provenance

Adapted from `New.Space.tsum_polyTerm_ratEmbed_mul`, `New.Space.geometricSide`,
`New.Space.geometricSide_coe_finset`, `New.Space.hasSum_geometricSide`,
`New.Space.geometricSide_translate`, and `New.Space.geometricSide_singleton_eq_zero_of_forall` in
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

/-! ### Fiber-restricted infinite sums -/

section Topological

variable {ι α X E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- A bijection `e : ι ≃ ι` that preserves `χ` and transports `K · x` to `K · y` on `χ ⁻¹' S`
preserves the fiber-restricted sum `∑' i : χ ⁻¹' S, K i ·`. -/
theorem tsum_preimage_eq_of_equiv {χ : ι → α} {K : ι → X → E} (S : Set α) (e : ι ≃ ι)
    (hχ : ∀ i, χ (e i) = χ i) {x y : X} (hK : ∀ i, χ i ∈ S → K (e i) x = K i y) :
    ∑' i : χ ⁻¹' S, K i x = ∑' i : χ ⁻¹' S, K i y := by
  let e' : χ ⁻¹' S ≃ χ ⁻¹' S :=
    { toFun i := ⟨e i, by rw [Set.mem_preimage, hχ]; exact i.property⟩
      invFun i := ⟨e.symm i, by
        rw [Set.mem_preimage, ← hχ (e.symm i), e.apply_symm_apply]
        exact i.property⟩
      left_inv i := Subtype.ext (e.symm_apply_apply i)
      right_inv i := Subtype.ext (e.apply_symm_apply i) }
  rw [← e'.tsum_eq]
  exact tsum_congr fun i ↦ hK i i.property

/-- For a finite subset `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ K i x` is summable for
`a ∈ F`, the sum over `χ ⁻¹' F` decomposes as the finite sum over `a ∈ F` of the fiber sums. -/
theorem tsum_preimage_coe_finset [ContinuousAdd E] [T2Space E] {χ : ι → α} {K : ι → X → E}
    (F : Finset α) {x : X} (hs : ∀ a ∈ F, Summable fun i : χ ⁻¹' {a} ↦ K i x) :
    ∑' i : χ ⁻¹' (F : Set α), K i x = ∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x := by
  classical
  simp_rw [tsum_subtype (f := fun i ↦ K i x)]
  rw [← Summable.tsum_finsetSum fun a ha ↦
    (summable_subtype_iff_indicator (f := fun i ↦ K i x)).mp (hs a ha)]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : χ i ∈ F <;> simp [Set.indicator, hi]

end Topological

/-! ### Bochner integration over fibers -/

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
  exact tsum_preimage_coe_finset F hx

/-- **Fiberwise decomposition of a Bochner integral of an infinite sum.** On a measure space
`(X, μ)` with a countable target `α` and a real Banach space `E`, if `i ↦ K i x` is a.e. summable,
each fiber sum `x ↦ ∑' i : χ ⁻¹' {a}, K i x` is a.e. strongly measurable, and the finite partial
sums `x ↦ ∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x` are uniformly dominated a.e. by an integrable function
`g : X → ℝ`, then the fiber integrals `a ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` sum to
`∫ x, ∑' i, K i x ∂μ`. -/
theorem hasSum_integral_tsum_fiber [CompleteSpace E] [Countable α] {χ : ι → α} {K : ι → X → E}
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

/-- A measure-preserving measurable embedding `T : X → Y` transporting `K'` to `K ∘ T` a.e. on
`χ ⁻¹' S` preserves the Bochner integral of `x ↦ ∑' i : χ ⁻¹' S, K i x`. -/
theorem integral_tsum_preimage_eq_of_measurePreserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {χ : ι → α} {K : ι → Y → E} {K' : ι → X → E} (S : Set α) {T : X → Y}
    (hT : MeasurePreserving T μ ν) (hTe : MeasurableEmbedding T)
    (hK : ∀ᵐ x ∂μ, ∀ i, χ i ∈ S → K' i x = K i (T x)) :
    ∫ x, ∑' i : χ ⁻¹' S, K' i x ∂μ = ∫ y, ∑' i : χ ⁻¹' S, K i y ∂ν := by
  have hcomp : (fun x ↦ ∑' i : χ ⁻¹' S, K' i x) =ᵐ[μ] fun x ↦ ∑' i : χ ⁻¹' S, K i (T x) := by
    filter_upwards [hK] with x hx
    exact tsum_congr fun i ↦ hx i i.property
  rw [integral_congr_ae hcomp]
  exact hT.integral_comp hTe fun y ↦ ∑' i : χ ⁻¹' S, K i y

end Bochner

end MeasureTheory
