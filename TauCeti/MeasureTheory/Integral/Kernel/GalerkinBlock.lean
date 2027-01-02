/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Galerkin blocks of integral kernels

Let `κ : α → β → 𝕜` be a kernel, `μ` and `ν` measures on `α` and `β`, and `φ i`, `ψ j` families of
test functions on `α` and `β`. The **Galerkin block** of `κ` is the matrix with entries

`∫∫ φ i x * κ x y * ψ j y d(μ × ν)`.

It is the block, for one pair of clusters, of the Galerkin discretization of the integral
operator of `κ`. This file collects the two facts about Galerkin blocks that make low-rank
compression of such matrices work.

* A **separable** kernel `κ x y = ∑ₖ pₖ x * cₖ y` with `r` terms has a Galerkin block that
  factors as the product of the `ι × r` matrix `∫ φ i pₖ dμ` and the `r × ι'` matrix
  `∫ cₖ ψ j dν`, so its rank is at most `r`.
* If two kernels differ by at most `B` on a product set `X × Y` carrying the test functions, then
  the entries of their Galerkin blocks differ by at most `B ‖φ i‖₁ ‖ψ j‖₁`.

Together they reduce the low-rank approximation of a Galerkin block to a pointwise separable
approximation of its kernel on `X × Y`, such as a Taylor expansion of an asymptotically smooth
kernel in `TauCeti.Analysis.Calculus.Taylor.GalerkinBlock`.

## Main declarations

* `TauCeti.galerkinBlock κ μ ν φ ψ`: the Galerkin block.
* `TauCeti.galerkinBlock_apply_eq_integral_integral`: its entries as iterated integrals.
* `TauCeti.galerkinBlock_eq_mul_of_eq_sum`: the factorization for a separable kernel.
* `TauCeti.rank_galerkinBlock_le_of_eq_sum`: the rank bound for a separable kernel.
* `TauCeti.integrable_galerkin_integrand_of_continuousOn`: integrability of the Galerkin integrand
  of a kernel continuous on a compact product.
* `TauCeti.norm_galerkinBlock_apply_sub_le`: the entrywise comparison of two kernels close on
  `X × Y`.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer Series in Computational
  Mathematics 49, Springer (2015), (5.9) and Theorem 5.8.
-/

public section

noncomputable section

open MeasureTheory Function Set

namespace TauCeti

variable {α β 𝕜 ι ι' σ : Type*} [MeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
  {μ : Measure α} {ν : Measure β} {κ κ' : α → β → 𝕜} {φ : ι → α → 𝕜} {ψ : ι' → β → 𝕜}

/-- The **Galerkin block** of a kernel `κ` for the test functions `φ i` on `α` and `ψ j` on `β`:
the matrix whose entry `(i, j)` is `∫∫ φ i x * κ x y * ψ j y` against the product measure
`μ × ν`. -/
def galerkinBlock (κ : α → β → 𝕜) (μ : Measure α) (ν : Measure β) (φ : ι → α → 𝕜)
    (ψ : ι' → β → 𝕜) : Matrix ι ι' 𝕜 :=
  Matrix.of fun i j ↦ ∫ z, φ i z.1 * κ z.1 z.2 * ψ j z.2 ∂μ.prod ν

@[simp]
theorem galerkinBlock_apply (i : ι) (j : ι') :
    galerkinBlock κ μ ν φ ψ i j = ∫ z, φ i z.1 * κ z.1 z.2 * ψ j z.2 ∂μ.prod ν :=
  (rfl)

/-- By Fubini's theorem, an entry of a Galerkin block with integrable integrand is the iterated
integral `∫ (∫ φ i x * κ x y * ψ j y dν(y)) dμ(x)`. -/
theorem galerkinBlock_apply_eq_integral_integral [SFinite μ] [SFinite ν] {i : ι} {j : ι'}
    (h : Integrable (fun z ↦ φ i z.1 * κ z.1 z.2 * ψ j z.2) (μ.prod ν)) :
    galerkinBlock κ μ ν φ ψ i j = ∫ x, ∫ y, φ i x * κ x y * ψ j y ∂ν ∂μ :=
  integral_prod _ h

section Separable

variable [Fintype σ] {p : σ → α → 𝕜} {c : σ → β → 𝕜}

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- The Galerkin integrand of a separable kernel `κ x y = ∑ₖ pₖ x * cₖ y` is a finite sum of
products of a function of `x` and a function of `y`. -/
private theorem galerkin_integrand_eq_sum (hκ : ∀ x y, κ x y = ∑ k, p k x * c k y)
    (f : α → 𝕜) (g : β → 𝕜) :
    (fun z : α × β ↦ f z.1 * κ z.1 z.2 * g z.2) =
      fun z ↦ ∑ k, (f z.1 * p k z.1) * (c k z.2 * g z.2) := by
  ext z
  rw [hκ, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The Galerkin integrand of a separable kernel `κ x y = ∑ₖ pₖ x * cₖ y` is integrable for the
product measure when every `φ i * pₖ` and every `cₖ * ψ j` is integrable. -/
theorem integrable_galerkin_integrand_of_eq_sum (hκ : ∀ x y, κ x y = ∑ k, p k x * c k y)
    {f : α → 𝕜} {g : β → 𝕜} (hp : ∀ k, Integrable (fun x ↦ f x * p k x) μ)
    (hc : ∀ k, Integrable (fun y ↦ c k y * g y) ν) :
    Integrable (fun z : α × β ↦ f z.1 * κ z.1 z.2 * g z.2) (μ.prod ν) := by
  rw [galerkin_integrand_eq_sum hκ]
  exact integrable_finsetSum _ fun k _ ↦ (hp k).mul_prod (hc k)

/-- **Galerkin blocks of separable kernels.** If `κ x y = ∑ₖ pₖ x * cₖ y`, and every `φ i * pₖ`
and every `cₖ * ψ j` is integrable, then the Galerkin block of `κ` is the product of the matrix
`∫ φ i pₖ dμ` and the matrix `∫ cₖ ψ j dν`. -/
theorem galerkinBlock_eq_mul_of_eq_sum [SFinite μ] [SFinite ν]
    (hκ : ∀ x y, κ x y = ∑ k, p k x * c k y)
    (hp : ∀ i k, Integrable (fun x ↦ φ i x * p k x) μ)
    (hc : ∀ k j, Integrable (fun y ↦ c k y * ψ j y) ν) :
    galerkinBlock κ μ ν φ ψ =
      Matrix.of (fun i k ↦ ∫ x, φ i x * p k x ∂μ) * Matrix.of fun k j ↦ ∫ y, c k y * ψ j y ∂ν := by
  ext i j
  rw [galerkinBlock_apply, galerkin_integrand_eq_sum hκ,
    integral_finsetSum _ fun k _ ↦ (hp i k).mul_prod (hc k j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ integral_prod_mul (fun x ↦ φ i x * p k x) fun y ↦
    c k y * ψ j y

/-- **Rank of the Galerkin block of a separable kernel.** If `κ x y = ∑ₖ pₖ x * cₖ y` is a sum
of `r` products, and every `φ i * pₖ` and every `cₖ * ψ j` is integrable, then the Galerkin
block of `κ` has rank at most `r`. -/
theorem rank_galerkinBlock_le_of_eq_sum [SFinite μ] [SFinite ν] [Finite ι']
    (hκ : ∀ x y, κ x y = ∑ k, p k x * c k y)
    (hp : ∀ i k, Integrable (fun x ↦ φ i x * p k x) μ)
    (hc : ∀ k j, Integrable (fun y ↦ c k y * ψ j y) ν) :
    (galerkinBlock κ μ ν φ ψ).rank ≤ Fintype.card σ := by
  rw [galerkinBlock_eq_mul_of_eq_sum hκ hp hc]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

end Separable

/-- The Galerkin integrand of a kernel continuous on a compact product `X × Y` is integrable for
the product measure, when the test functions are integrable and vanish outside `X` and `Y`. -/
theorem integrable_galerkin_integrand_of_continuousOn [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [OpensMeasurableSpace (α × β)] {X : Set α} {Y : Set β}
    {f : α → 𝕜} {g : β → 𝕜} (hκ : ContinuousOn (uncurry κ) (X ×ˢ Y)) (hX : IsCompact X)
    (hY : IsCompact Y) (hf : Integrable f μ) (hg : Integrable g ν) (hfX : support f ⊆ X)
    (hgY : support g ⊆ Y) :
    Integrable (fun z : α × β ↦ f z.1 * κ z.1 z.2 * g z.2) (μ.prod ν) := by
  have hXY := hX.prod hY
  have hm := hXY.measurableSet
  obtain ⟨C, hC⟩ := hXY.exists_bound_of_continuousOn hκ
  -- Off `X × Y` the integrand vanishes, so `κ` may be replaced by its indicator on `X × Y`,
  -- which is bounded and a.e. strongly measurable.
  have heq : (fun z : α × β ↦ f z.1 * κ z.1 z.2 * g z.2) =
      fun z ↦ f z.1 * g z.2 * (X ×ˢ Y).indicator (uncurry κ) z := by
    ext z
    by_cases hz : z ∈ X ×ˢ Y
    · rw [indicator_of_mem hz, uncurry_apply_pair]
      ring
    · rw [indicator_of_notMem hz, mul_zero]
      rcases not_and_or.1 (mem_prod.not.1 hz) with hx | hy
      · rw [notMem_support.1 fun h ↦ hx (hfX h), zero_mul, zero_mul]
      · rw [notMem_support.1 fun h ↦ hy (hgY h), mul_zero]
  rw [heq]
  refine (hf.mul_prod hg).mul_bdd ((aestronglyMeasurable_indicator_iff hm).2
    (hκ.aestronglyMeasurable hm)) (Filter.Eventually.of_forall fun z ↦ ?_) (c := |C|)
  by_cases hz : z ∈ X ×ˢ Y
  · rw [indicator_of_mem hz]
    exact (hC z hz).trans (le_abs_self C)
  · rw [indicator_of_notMem hz, norm_zero]
    exact abs_nonneg C

/-- **Comparison of Galerkin blocks.** Let the test functions `φ i` and `ψ j` be integrable and
vanish outside `X` and `Y` respectively. If `‖κ x y - κ' x y‖ ≤ B` on `X × Y` and both Galerkin
integrands are integrable, then the entries `(i, j)` of the Galerkin blocks of `κ` and `κ'` differ
by at most `B ‖φ i‖₁ ‖ψ j‖₁`. -/
theorem norm_galerkinBlock_apply_sub_le [SFinite μ] [SFinite ν] {X : Set α} {Y : Set β}
    {B : ℝ} {i : ι} {j : ι'}
    (hκ : Integrable (fun z ↦ φ i z.1 * κ z.1 z.2 * ψ j z.2) (μ.prod ν))
    (hκ' : Integrable (fun z ↦ φ i z.1 * κ' z.1 z.2 * ψ j z.2) (μ.prod ν))
    (hφ : Integrable (φ i) μ) (hψ : Integrable (ψ j) ν)
    (hφX : support (φ i) ⊆ X) (hψY : support (ψ j) ⊆ Y)
    (hB : ∀ x ∈ X, ∀ y ∈ Y, ‖κ x y - κ' x y‖ ≤ B) :
    ‖galerkinBlock κ μ ν φ ψ i j - galerkinBlock κ' μ ν φ ψ i j‖ ≤
      B * ((∫ x, ‖φ i x‖ ∂μ) * ∫ y, ‖ψ j y‖ ∂ν) := by
  rw [galerkinBlock_apply, galerkinBlock_apply, ← integral_sub hκ hκ', ← integral_prod_mul,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hφ.norm.mul_prod hψ.norm).const_mul B)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hsub : φ i z.1 * κ z.1 z.2 * ψ j z.2 - φ i z.1 * κ' z.1 z.2 * ψ j z.2 =
      φ i z.1 * (κ z.1 z.2 - κ' z.1 z.2) * ψ j z.2 := by ring
  rw [hsub, norm_mul, norm_mul]
  by_cases hx : z.1 ∈ X
  · by_cases hy : z.2 ∈ Y
    · calc ‖φ i z.1‖ * ‖κ z.1 z.2 - κ' z.1 z.2‖ * ‖ψ j z.2‖ ≤ ‖φ i z.1‖ * B * ‖ψ j z.2‖ := by
            gcongr; exact hB _ hx _ hy
        _ = B * (‖φ i z.1‖ * ‖ψ j z.2‖) := by ring
    · simp [notMem_support.1 fun h ↦ hy (hψY h)]
  · simp [notMem_support.1 fun h ↦ hx (hφX h)]

end TauCeti
