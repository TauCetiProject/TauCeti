/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.SpecialFunctions.Log.KernelExpansion
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Domination

/-!
# Galerkin blocks of separable kernels

For a kernel `κ` on `α × β` and test functions `φ i` on `α` and `ψ j` on `β`, the **Galerkin block**
is the matrix with the entries `∫∫ φ i x * κ x y * ψ j y`
(`MeasureTheory.galerkinBlock`). A discretized integral operator has such a matrix as the
block belonging to two clusters of test functions. If `κ` is separable, that is, a finite sum
`∑ k, f k x * g k y`, the block has rank at most the number of terms. If `κ` is only close to a
separable kernel where the test functions do not vanish, replacing it by the separable one gives a
block of low rank with a small error:

* if the kernels differ by at most `B`, the entries differ by at most `B ‖φ i‖₁ ‖ψ j‖₁`;
* on spaces of finite measure, the bilinear form of the difference is at most
  `B (μ(α) ν(β)) ^ (1 / 2)` times the product of the `L²` norms of the two linear combinations of
  test functions.

This is applied to the logarithmic kernel `log |y - x|` on two separated intervals, with its Taylor
approximation in `x` about the midpoint of the first interval.

## Main definitions

* `MeasureTheory.galerkinBlock κ φ ψ μ ν`: the Galerkin block.

## Main results

* `MeasureTheory.norm_integral_integral_mul_mul_le_of_ae_norm_le`: the double integral of a kernel
  bounded by `B` against two integrable functions `u` and `v` is at most `B ‖u‖₁ ‖v‖₁` in norm.
* `MeasureTheory.galerkinBlock_sub`, `MeasureTheory.dotProduct_galerkinBlock_mulVec`: the block of a
  difference of kernels, and the bilinear form of a block.
* `MeasureTheory.galerkinBlock_sum_mul`, `MeasureTheory.rank_galerkinBlock_sum_mul_le`: the block of
  a separable kernel is a product of two matrices of single integrals, so its rank is at most the
  number of terms.
* `MeasureTheory.integrable_mul_sum_mul_mul_prod`,
  `MeasureTheory.Integrable.mul_mul_prod_of_ae_norm_sub_le`: integrability of the integrand of an
  entry, for a separable kernel and for a kernel close to one with this property.
* `MeasureTheory.norm_galerkinBlock_apply_sub_le`,
  `MeasureTheory.norm_dotProduct_galerkinBlock_sub_mulVec_le`: the two error bounds.
* `MeasureTheory.rank_galerkinBlock_log_taylor_le`,
  `MeasureTheory.abs_galerkinBlock_log_sub_taylor_le`: for the logarithmic kernel and integrable
  test functions supported in `[a, b]` and `[c, d]`, `b < c`, the Taylor approximation with `r ≥ 1`
  terms gives a block of rank at most `r` with entrywise error at most
  `(2 + η) / (2 r) · (η / (2 + η)) ^ r ‖φ i‖₁ ‖ψ j‖₁`, where `η = (b - a) / (c - b)`. The error
  bound holds with `[c, ∞)` in place of `[c, d]`.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015, (5.9), p. 88,
  Theorem 5.8, p. 89, and Remark 4.13, (4.16a,b), pp. 63–64.
-/

public section

open Function Matrix

namespace MeasureTheory

variable {α β I J K 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β}

/-- The pointwise bound of a kernel paired with two functions. -/
private theorem ae_norm_mul_kernel_mul_le [NonUnitalSeminormedRing 𝕜] {κ : α → β → 𝕜} {u : α → 𝕜}
    {v : β → 𝕜} {B : ℝ}
    (h : ∀ᵐ p : α × β ∂μ.prod ν, u p.1 ≠ 0 → v p.2 ≠ 0 → ‖κ p.1 p.2‖ ≤ B) :
    ∀ᵐ p : α × β ∂μ.prod ν, ‖u p.1 * κ p.1 p.2 * v p.2‖ ≤ B * (‖u p.1‖ * ‖v p.2‖) := by
  filter_upwards [h] with p hp
  rcases eq_or_ne (u p.1) 0 with hu | hu
  · simp [hu]
  rcases eq_or_ne (v p.2) 0 with hv | hv
  · simp [hv]
  calc ‖u p.1 * κ p.1 p.2 * v p.2‖ ≤ ‖u p.1‖ * ‖κ p.1 p.2‖ * ‖v p.2‖ := norm_mul₃_le
    _ ≤ ‖u p.1‖ * B * ‖v p.2‖ := by gcongr; exact hp hu hv
    _ = B * (‖u p.1‖ * ‖v p.2‖) := by ring

/-- **A bounded kernel paired with two integrable functions.** If `‖κ x y‖ ≤ B` for almost all
`(x, y)` with `u x ≠ 0` and `v y ≠ 0`, then the iterated integral of `u x * κ x y * v y` is at most
`B ‖u‖₁ ‖v‖₁` in norm. No measurability of `κ` is needed: an integral that does not exist is `0`. -/
theorem norm_integral_integral_mul_mul_le_of_ae_norm_le [SFinite ν] [NonUnitalNormedRing 𝕜]
    [NormedSpace ℝ 𝕜] {κ : α → β → 𝕜} {u : α → 𝕜} {v : β → 𝕜} {B : ℝ} (hu : Integrable u μ)
    (hv : Integrable v ν)
    (h : ∀ᵐ p : α × β ∂μ.prod ν, u p.1 ≠ 0 → v p.2 ≠ 0 → ‖κ p.1 p.2‖ ≤ B) :
    ‖∫ x, ∫ y, u x * κ x y * v y ∂ν ∂μ‖ ≤ B * ((∫ x, ‖u x‖ ∂μ) * ∫ y, ‖v y‖ ∂ν) := by
  have hx : ∀ᵐ x ∂μ, ‖∫ y, u x * κ x y * v y ∂ν‖ ≤ B * (‖u x‖ * ∫ y, ‖v y‖ ∂ν) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_norm_mul_kernel_mul_le h)] with x hx
    rw [← integral_const_mul, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hv.norm.const_mul _).const_mul _) hx
  rw [← integral_mul_const, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hu.norm.mul_const _).const_mul _) hx

variable [RCLike 𝕜]

/-- The **Galerkin block** of a kernel `κ` for the test functions `φ i` and `ψ j`: the matrix with
the entries `∫∫ φ i x * κ x y * ψ j y`. The test functions are not conjugated. -/
noncomputable def galerkinBlock (κ : α → β → 𝕜) (φ : I → α → 𝕜) (ψ : J → β → 𝕜) (μ : Measure α)
    (ν : Measure β) : Matrix I J 𝕜 :=
  .of fun i j ↦ ∫ x, ∫ y, φ i x * κ x y * ψ j y ∂ν ∂μ

/-- The entries of `galerkinBlock` are double integrals. -/
theorem galerkinBlock_apply (κ : α → β → 𝕜) (φ : I → α → 𝕜) (ψ : J → β → 𝕜) (μ : Measure α)
    (ν : Measure β) (i : I) (j : J) :
    galerkinBlock κ φ ψ μ ν i j = ∫ x, ∫ y, φ i x * κ x y * ψ j y ∂ν ∂μ := by
  rw [galerkinBlock, of_apply]

/-- The Galerkin block is additive in the kernel, stated for a difference. -/
theorem galerkinBlock_sub [SFinite ν] {κ κ' : α → β → 𝕜} {φ : I → α → 𝕜} {ψ : J → β → 𝕜}
    (hκ : ∀ i j, Integrable (fun p : α × β ↦ φ i p.1 * κ p.1 p.2 * ψ j p.2) (μ.prod ν))
    (hκ' : ∀ i j, Integrable (fun p : α × β ↦ φ i p.1 * κ' p.1 p.2 * ψ j p.2) (μ.prod ν)) :
    galerkinBlock (fun x y ↦ κ x y - κ' x y) φ ψ μ ν =
      galerkinBlock κ φ ψ μ ν - galerkinBlock κ' φ ψ μ ν := by
  ext i j
  simp only [Matrix.sub_apply, galerkinBlock_apply, mul_sub, sub_mul]
  rw [← integral_sub (hκ i j).integral_prod_left (hκ' i j).integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [((integrable_prod_iff (hκ i j).1).1 (hκ i j)).1,
    ((integrable_prod_iff (hκ' i j).1).1 (hκ' i j)).1] with x hx hx'
  exact integral_sub hx hx'

/-- The bilinear form of a Galerkin block is the double integral of the kernel against the linear
combinations of the test functions. -/
theorem dotProduct_galerkinBlock_mulVec [Fintype I] [Fintype J] [SFinite ν] {κ : α → β → 𝕜}
    {φ : I → α → 𝕜} {ψ : J → β → 𝕜}
    (hκ : ∀ i j, Integrable (fun p : α × β ↦ φ i p.1 * κ p.1 p.2 * ψ j p.2) (μ.prod ν))
    (ξ : I → 𝕜) (η : J → 𝕜) :
    ξ ⬝ᵥ galerkinBlock κ φ ψ μ ν *ᵥ η =
      ∫ x, ∫ y, (∑ i, ξ i * φ i x) * κ x y * (∑ j, η j * ψ j y) ∂ν ∂μ := by
  have hsum (x : α) (y : β) : (∑ i, ξ i * φ i x) * κ x y * (∑ j, η j * ψ j y) =
      ∑ i, ∑ j, ξ i * η j * (φ i x * κ x y * ψ j y) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hy : ∀ᵐ x ∂μ, ∫ y, (∑ i, ξ i * φ i x) * κ x y * (∑ j, η j * ψ j y) ∂ν =
      ∑ i, ∑ j, ξ i * η j * ∫ y, φ i x * κ x y * ψ j y ∂ν := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      ((integrable_prod_iff (hκ i j).1).1 (hκ i j)).1] with x hx
    simp only [hsum]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hx i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hx i j).const_mul _]
    simp only [integral_const_mul]
  have hint (i : I) (j : J) := (hκ i j).integral_prod_left.const_mul (ξ i * η j)
  rw [integral_congr_ae hy,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, mulVec, Finset.mul_sum, galerkinBlock_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

section Separable

variable [Fintype K] {f : K → α → 𝕜} {g : K → β → 𝕜} {φ : I → α → 𝕜} {ψ : J → β → 𝕜}

/-- The Galerkin block of a separable kernel `∑ k, f k x * g k y` is the product of the matrices of
the integrals `∫ φ i * f k` and `∫ g k * ψ j`. -/
theorem galerkinBlock_sum_mul (hf : ∀ i k, Integrable (fun x ↦ φ i x * f k x) μ)
    (hg : ∀ k j, Integrable (fun y ↦ g k y * ψ j y) ν) :
    galerkinBlock (fun x y ↦ ∑ k, f k x * g k y) φ ψ μ ν =
      (of fun i k ↦ ∫ x, φ i x * f k x ∂μ) * of fun k j ↦ ∫ y, g k y * ψ j y ∂ν := by
  ext i j
  have hsum (x : α) (y : β) : φ i x * (∑ k, f k x * g k y) * ψ j y =
      ∑ k, φ i x * f k x * (g k y * ψ j y) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [galerkinBlock_apply, Matrix.mul_apply, of_apply, hsum]
  have hy (x : α) : ∫ y, ∑ k, φ i x * f k x * (g k y * ψ j y) ∂ν =
      ∑ k, φ i x * f k x * ∫ y, g k y * ψ j y ∂ν := by
    rw [integral_finsetSum _ fun k _ ↦ (hg k j).const_mul _]
    simp only [integral_const_mul]
  simp only [hy]
  rw [integral_finsetSum _ fun k _ ↦ (hf i k).mul_const _]
  simp only [integral_mul_const]

/-- **Low rank of the Galerkin block of a separable kernel**: the rank is at most the number of
terms of the kernel. -/
theorem rank_galerkinBlock_sum_mul_le (hf : ∀ i k, Integrable (fun x ↦ φ i x * f k x) μ)
    (hg : ∀ k j, Integrable (fun y ↦ g k y * ψ j y) ν) :
    (galerkinBlock (fun x y ↦ ∑ k, f k x * g k y) φ ψ μ ν).rank ≤ Fintype.card K := by
  rw [galerkinBlock_sum_mul hf hg, ← finrank_span_range_col]
  -- The columns of a product `A * B` lie in the range of `A`; there may be infinitely many.
  generalize (of fun i k ↦ ∫ x, φ i x * f k x ∂μ) = A
  have hle (M : Matrix K J 𝕜) :
      Submodule.span 𝕜 (Set.range (A * M).col) ≤ LinearMap.range A.mulVecLin :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun j ↦ ⟨M.col j, by
      rw [mulVecLin_apply, col_mul_eq_mulVec_col]⟩
  exact (Submodule.finrank_mono (hle _)).trans
    ((LinearMap.finrank_range_le _).trans_eq (Module.finrank_fintype_fun_eq_card 𝕜))

/-- The integrand of an entry of the Galerkin block of a separable kernel is integrable on the
product. -/
theorem integrable_mul_sum_mul_mul_prod {u : α → 𝕜} {v : β → 𝕜}
    (hf : ∀ k, Integrable (fun x ↦ u x * f k x) μ) (hg : ∀ k, Integrable (fun y ↦ g k y * v y) ν) :
    Integrable (fun p : α × β ↦ u p.1 * (∑ k, f k p.1 * g k p.2) * v p.2) (μ.prod ν) := by
  refine (integrable_finsetSum Finset.univ fun k _ ↦ (hf k).mul_prod (hg k)).congr
    (.of_forall fun p ↦ ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Separable

section Error

variable {κ κ' : α → β → 𝕜} {φ : I → α → 𝕜} {ψ : J → β → 𝕜} {B : ℝ}

/-- A kernel is integrable against two integrable functions if it is close, where these do not
vanish, to a kernel that is. -/
theorem Integrable.mul_mul_prod_of_ae_norm_sub_le {u : α → 𝕜} {v : β → 𝕜}
    (hκ' : Integrable (fun p : α × β ↦ u p.1 * κ' p.1 p.2 * v p.2) (μ.prod ν))
    (hκ : AEStronglyMeasurable (fun p : α × β ↦ u p.1 * κ p.1 p.2 * v p.2) (μ.prod ν))
    (hu : Integrable u μ) (hv : Integrable v ν)
    (h : ∀ᵐ p : α × β ∂μ.prod ν, u p.1 ≠ 0 → v p.2 ≠ 0 → ‖κ p.1 p.2 - κ' p.1 p.2‖ ≤ B) :
    Integrable (fun p : α × β ↦ u p.1 * κ p.1 p.2 * v p.2) (μ.prod ν) := by
  have hdiff : Integrable (fun p : α × β ↦ u p.1 * κ p.1 p.2 * v p.2 -
      u p.1 * κ' p.1 p.2 * v p.2) (μ.prod ν) := by
    refine ((hu.norm.mul_prod hv.norm).const_mul B).mono' (hκ.sub hκ'.1) ?_
    filter_upwards [ae_norm_mul_kernel_mul_le (κ := fun x y ↦ κ x y - κ' x y) h] with p hp
    rwa [mul_sub, sub_mul] at hp
  exact (hdiff.add hκ').congr (.of_forall fun p ↦ sub_add_cancel _ _)

/-- **Entries of the Galerkin block of an approximate kernel.** If `κ` and `κ'` differ by at most
`B` where `φ i x ≠ 0` and `ψ j y ≠ 0`, then the entries `(i, j)` of their Galerkin blocks differ by
at most `B ‖φ i‖₁ ‖ψ j‖₁`. The kernels need not be integrable against `φ i` and `ψ j`: if the
integral of one does not exist, neither does that of the other. -/
theorem norm_galerkinBlock_apply_sub_le [SFinite ν] {i : I} {j : J} (hφ : Integrable (φ i) μ)
    (hψ : Integrable (ψ j) ν)
    (hκ : AEStronglyMeasurable (fun p : α × β ↦ φ i p.1 * κ p.1 p.2 * ψ j p.2) (μ.prod ν))
    (hκ' : AEStronglyMeasurable (fun p : α × β ↦ φ i p.1 * κ' p.1 p.2 * ψ j p.2) (μ.prod ν))
    (h : ∀ᵐ p : α × β ∂μ.prod ν, φ i p.1 ≠ 0 → ψ j p.2 ≠ 0 → ‖κ p.1 p.2 - κ' p.1 p.2‖ ≤ B) :
    ‖galerkinBlock κ φ ψ μ ν i j - galerkinBlock κ' φ ψ μ ν i j‖ ≤
      B * ((∫ x, ‖φ i x‖ ∂μ) * ∫ y, ‖ψ j y‖ ∂ν) := by
  have hb := ae_norm_mul_kernel_mul_le (κ := fun x y ↦ κ x y - κ' x y) h
  have hx : ∀ᵐ x ∂μ, ‖(∫ y, φ i x * κ x y * ψ j y ∂ν) - ∫ y, φ i x * κ' x y * ψ j y ∂ν‖ ≤
      B * (‖φ i x‖ * ∫ y, ‖ψ j y‖ ∂ν) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hb, hκ.prodMk_left, hκ'.prodMk_left] with x hx h₁ h₂
    rw [← integral_const_mul, ← integral_const_mul]
    refine h₁.norm_integral_sub_integral_le_of_norm_sub_le h₂
      ((hψ.norm.const_mul _).const_mul _) (hx.mono fun y hy ↦ ?_)
    rwa [mul_sub, sub_mul] at hy
  rw [galerkinBlock_apply, galerkinBlock_apply, ← integral_mul_const, ← integral_const_mul]
  exact hκ.integral_prod_right'.norm_integral_sub_integral_le_of_norm_sub_le
    hκ'.integral_prod_right' ((hφ.norm.mul_const _).const_mul _) hx

/-- **Bilinear form of the Galerkin block of an approximate kernel.** If `κ` and `κ'` differ by at
most `B` almost everywhere, the measures are finite and the test functions are square integrable,
then the difference `D` of the Galerkin blocks satisfies
`‖ξᵀ D η‖ ≤ B (μ(α) ν(β)) ^ (1 / 2) ‖∑ i, ξ i * φ i‖₂ ‖∑ j, η j * ψ j‖₂`. For kernels on clusters
`X` and `Y` of a larger space, take the restrictions of the measures to `X` and `Y`. -/
theorem norm_dotProduct_galerkinBlock_sub_mulVec_le [Fintype I] [Fintype J] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hφ : ∀ i, MemLp (φ i) 2 μ) (hψ : ∀ j, MemLp (ψ j) 2 ν)
    (hκ : ∀ i j, AEStronglyMeasurable (fun p : α × β ↦ φ i p.1 * κ p.1 p.2 * ψ j p.2) (μ.prod ν))
    (hκ' : ∀ i j, Integrable (fun p : α × β ↦ φ i p.1 * κ' p.1 p.2 * ψ j p.2) (μ.prod ν))
    (h : ∀ᵐ p : α × β ∂μ.prod ν, ‖κ p.1 p.2 - κ' p.1 p.2‖ ≤ B) (ξ : I → 𝕜) (η : J → 𝕜) :
    ‖ξ ⬝ᵥ (galerkinBlock κ φ ψ μ ν - galerkinBlock κ' φ ψ μ ν) *ᵥ η‖ ≤
      B * √(μ.real Set.univ * ν.real Set.univ) *
        (√(∫ x, ‖∑ i, ξ i * φ i x‖ ^ 2 ∂μ) * √(∫ y, ‖∑ j, η j * ψ j y‖ ^ 2 ∂ν)) := by
  have hint (i : I) (j : J) := (hκ' i j).mul_mul_prod_of_ae_norm_sub_le (hκ i j)
    ((hφ i).integrable one_le_two) ((hψ j).integrable one_le_two) (h.mono fun p hp _ _ ↦ hp)
  have hD (i : I) (j : J) : Integrable (fun p : α × β ↦
      φ i p.1 * (κ p.1 p.2 - κ' p.1 p.2) * ψ j p.2) (μ.prod ν) :=
    ((hint i j).sub (hκ' i j)).congr (.of_forall fun _ ↦ by
      simp only [Pi.sub_apply, mul_sub, sub_mul])
  have hu : MemLp (fun x ↦ ∑ i, ξ i * φ i x) 2 μ :=
    memLp_finsetSum _ fun i _ ↦ (hφ i).const_mul (ξ i)
  have hv : MemLp (fun y ↦ ∑ j, η j * ψ j y) 2 ν :=
    memLp_finsetSum _ fun j _ ↦ (hψ j).const_mul (η j)
  rw [← galerkinBlock_sub hint hκ', dotProduct_galerkinBlock_mulVec hD]
  refine (norm_integral_integral_mul_mul_le_of_ae_norm_le (hu.integrable one_le_two)
    (hv.integrable one_le_two) (h.mono fun p hp _ _ ↦ hp)).trans ?_
  rcases le_or_gt 0 B with hB | hB
  · have hu₁ := TauCeti.setIntegral_norm_le_sqrt_mul_sqrt (measure_ne_top μ Set.univ) subset_rfl
      (hu.integrable_norm_pow two_ne_zero).integrableOn
    have hv₁ := TauCeti.setIntegral_norm_le_sqrt_mul_sqrt (measure_ne_top ν Set.univ) subset_rfl
      (hv.integrable_norm_pow two_ne_zero).integrableOn
    rw [setIntegral_univ, setIntegral_univ] at hu₁ hv₁
    rw [Real.sqrt_mul measureReal_nonneg, mul_assoc, mul_mul_mul_comm]
    gcongr
  · -- For `B < 0` the product measure is zero.
    have h₀ : (μ.prod ν).real Set.univ = 0 := by
      have hF : ∀ᵐ _ : α × β ∂μ.prod ν, False := h.mono fun _ hp ↦
        hB.not_ge ((norm_nonneg _).trans hp)
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
      rw [hF, measureReal_zero_apply]
    rw [← Set.univ_prod_univ, measureReal_prod_prod] at h₀
    rw [h₀, Real.sqrt_zero, mul_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hB.le (by positivity)

end Error

section Log

variable {μ ν : Measure ℝ} {φ : I → ℝ → ℝ} {ψ : J → ℝ → ℝ} {a b c d : ℝ}

/-- The Taylor approximation of the logarithmic kernel is a sum of `r` products. -/
private theorem log_taylor_eq_sum {r : ℕ} (hr : 1 ≤ r) (x₀ x y : ℝ) :
    Real.log (y - x₀) - ∑ l ∈ Finset.Ico 1 r, (x - x₀) ^ l / (l * (y - x₀) ^ l) =
      ∑ k : Fin r, (x - x₀) ^ (k : ℕ) *
        if (k : ℕ) = 0 then Real.log (y - x₀) else -((k : ℕ) * (y - x₀) ^ (k : ℕ))⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range fun k ↦ (x - x₀) ^ k *
      if k = 0 then Real.log (y - x₀) else -(k * (y - x₀) ^ k)⁻¹,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr, ite_eq_left rfl, pow_zero, one_mul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 (Finset.mem_Ico.1 hk).1), mul_neg, div_eq_mul_inv]

/-- The functions of `x` in the Taylor approximation of the logarithmic kernel are integrable
against a test function supported in `[a, b]`. -/
private theorem integrable_mul_log_taylor_left {u : ℝ → ℝ} (hu : Integrable u μ)
    (huX : support u ⊆ Set.Icc a b) (x₀ : ℝ) (k : ℕ) :
    Integrable (fun x ↦ u x * (x - x₀) ^ k) μ :=
  (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_left _ _).trans huX)).1
    (hu.integrableOn.mul_continuousOn (by fun_prop) isCompact_Icc)

/-- The functions of `y` in the Taylor approximation of the logarithmic kernel are integrable
against a test function supported in `[c, d]`. -/
private theorem integrable_log_taylor_right_mul {v : ℝ → ℝ} {x₀ : ℝ} (hv : Integrable v ν)
    (hvY : support v ⊆ Set.Icc c d) (hx₀ : x₀ ∉ Set.Icc c d) (k : ℕ) :
    Integrable (fun y ↦ (if k = 0 then Real.log (y - x₀) else -(k * (y - x₀) ^ k)⁻¹) * v y) ν := by
  have hne (y : ℝ) (hy : y ∈ Set.Icc c d) : y - x₀ ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hx₀ (h ▸ hy)
  have hg : ContinuousOn (fun y ↦ if k = 0 then Real.log (y - x₀) else -(k * (y - x₀) ^ k)⁻¹)
      (Set.Icc c d) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa only [ite_true] using ContinuousOn.log (by fun_prop) hne
    · simp only [hk, ite_false]
      exact (ContinuousOn.inv₀ (by fun_prop) fun y hy ↦
        mul_ne_zero (Nat.cast_ne_zero.2 hk) (pow_ne_zero _ (hne y hy))).neg
  exact (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right _ _).trans hvY)).1
      (hv.integrableOn.continuousOn_mul hg isCompact_Icc)

/-- **Low rank of the Galerkin block of the expanded logarithmic kernel.** Let the integrable test
functions `φ i` and `ψ j` be supported in `[a, b]` and `[c, d]`. For `r ≥ 1` and a centre `x₀`
outside `[c, d]`, the Galerkin block of the Taylor approximation with `r` terms of `log (y - x)` in
`x` about `x₀` has rank at most `r`. -/
theorem rank_galerkinBlock_log_taylor_le (hφ : ∀ i, Integrable (φ i) μ)
    (hψ : ∀ j, Integrable (ψ j) ν) (hφX : ∀ i, support (φ i) ⊆ Set.Icc a b)
    (hψY : ∀ j, support (ψ j) ⊆ Set.Icc c d) {x₀ : ℝ} (hx₀ : x₀ ∉ Set.Icc c d) {r : ℕ}
    (hr : 1 ≤ r) :
    (galerkinBlock (fun x y ↦ Real.log (y - x₀) -
      ∑ l ∈ Finset.Ico 1 r, (x - x₀) ^ l / (l * (y - x₀) ^ l)) φ ψ μ ν).rank ≤ r := by
  simp only [log_taylor_eq_sum hr]
  exact (rank_galerkinBlock_sum_mul_le (K := Fin r)
    (fun i k ↦ integrable_mul_log_taylor_left (hφ i) (hφX i) x₀ k)
    fun k j ↦ integrable_log_taylor_right_mul (hψ j) (hψY j) hx₀ k).trans_eq (Fintype.card_fin r)

/-- **Galerkin block of the logarithmic kernel on separated intervals.** Let the integrable test
functions `φ i` and `ψ j` be supported in `[a, b]` and `[c, ∞)` with `b < c`, and let
`η = (b - a) / (c - b)`. For `r ≥ 1`, replacing `log (y - x)` by its Taylor approximation with `r`
terms in `x` about `(a + b) / 2` changes the entry `(i, j)` of the Galerkin block by at most
`(2 + η) / (2 r) · (η / (2 + η)) ^ r ‖φ i‖₁ ‖ψ j‖₁`. -/
theorem abs_galerkinBlock_log_sub_taylor_le {i : I} {j : J} (hφ : Integrable (φ i) μ)
    (hψ : Integrable (ψ j) ν) (hφX : support (φ i) ⊆ Set.Icc a b)
    (hψY : support (ψ j) ⊆ Set.Ici c) (hbc : b < c) {r : ℕ} (hr : 1 ≤ r) :
    |galerkinBlock (fun x y ↦ Real.log (y - x)) φ ψ μ ν i j -
        galerkinBlock (fun x y ↦ Real.log (y - (a + b) / 2) -
          ∑ l ∈ Finset.Ico 1 r, (x - (a + b) / 2) ^ l / (l * (y - (a + b) / 2) ^ l)) φ ψ μ ν i j| ≤
      (2 + (b - a) / (c - b)) / (2 * r) * ((b - a) / (c - b) / (2 + (b - a) / (c - b))) ^ r *
        ((∫ x, |φ i x| ∂μ) * ∫ y, |ψ j y| ∂ν) := by
  -- The integrals over `y` may be restricted to a set on which `ν` is `σ`-finite.
  have hs := hψ.aefinStronglyMeasurable
  have hψ₀ : ∀ᵐ y ∂ν, y ∉ hs.sigmaFiniteSet → ψ j y = 0 :=
    (ae_restrict_iff' hs.measurableSet.compl).1 hs.ae_eq_zero_compl
  have hres (κ : ℝ → ℝ → ℝ) :
      galerkinBlock κ φ ψ μ ν i j = galerkinBlock κ φ ψ μ (ν.restrict hs.sigmaFiniteSet) i j := by
    rw [galerkinBlock_apply, galerkinBlock_apply]
    exact integral_congr_ae (.of_forall fun x ↦ (setIntegral_eq_integral_of_ae_compl_eq_zero
      (hψ₀.mono fun y hy h ↦ by rw [hy h, mul_zero])).symm)
  rw [hres, hres, ← setIntegral_eq_integral_of_ae_compl_eq_zero (μ := ν) (f := fun y ↦ |ψ j y|)
    (hψ₀.mono fun y hy h ↦ by rw [hy h, abs_zero])]
  have hmeas (κ : ℝ → ℝ → ℝ) (hκ : Measurable (uncurry κ)) : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ φ i p.1 * κ p.1 p.2 * ψ j p.2)
        (μ.prod (ν.restrict hs.sigmaFiniteSet)) :=
    (hφ.1.comp_fst.mul hκ.aestronglyMeasurable).mul hψ.1.restrict.comp_snd
  refine norm_galerkinBlock_apply_sub_le hφ hψ.restrict ?_ ?_
    (.of_forall fun p hx hy ↦ Real.abs_log_sub_taylor_le hbc hr (hφX hx) (hψY hy))
  · exact hmeas (fun x y ↦ Real.log (y - x)) (by unfold uncurry; fun_prop)
  · exact hmeas (fun x y ↦ Real.log (y - (a + b) / 2) -
      ∑ l ∈ Finset.Ico 1 r, (x - (a + b) / 2) ^ l / (l * (y - (a + b) / 2) ^ l))
      (by unfold uncurry; fun_prop)

end Log

end MeasureTheory
