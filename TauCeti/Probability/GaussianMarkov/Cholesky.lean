/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Coordinate

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Independence.Conditional

/-!
# Conditioning a Gaussian vector on its future through a factor of the precision

Let `x ~ N(μ, Q⁻¹)` on `ι → ℝ`, where the sites `ι` are linearly ordered and the precision factors
as `Q = L Lᵀ` with `L` lower triangular and invertible. The *future* of a site `i` is the set of
sites `j > i`. Row `i` of `Lᵀ (x - μ)` reads
`L_{ii} (x_i - μ_i) + ∑_{j > i} L_{ji} (x_j - μ_j) = z_i`, where `z = Lᵀ (x - μ)` is standard
Gaussian, and `z_i` is independent of the future of `i` because `Lᵀ Q⁻¹ = L⁻¹` is lower
triangular. Hence the conditional law of `x_i` given its future is
`N(μ_i - L_{ii}⁻¹ ∑_{j > i} L_{ji} (x_j - μ_j), L_{ii}⁻²)`.

For the lower Cholesky factor of `Q` this is the representation of a Gaussian Markov random field
that sparse Cholesky sampling and evaluation work with: `x` is generated backwards from its last
coordinate, each coordinate given its successors.

## Main results

* `TauCeti.Probability.condDistrib_gaussianLaw_future`: the conditional law of `x_i` given its
  future, for any invertible lower-triangular `L` with `L Lᵀ = Q`.
* `TauCeti.Probability.condDistrib_cholesky_future`: the same for the lower Cholesky factor
  `TauCeti.cholesky` of a positive-definite precision (Rue–Held, Theorem 2.7).

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.7, p. 35.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace TauCeti.Probability

section Innovation

variable {ι : Type*} [Fintype ι] {L Q : Matrix ι ι ℝ}

/-- If `L Lᵀ = Q` with `L` invertible, then `Lᵀ Q⁻¹ = L⁻¹`. -/
private theorem transpose_mul_inv_eq_inv [DecidableEq ι] (hdet : IsUnit L.det)
    (hLQ : L * Lᵀ = Q) : Lᵀ * Q⁻¹ = L⁻¹ := by
  rw [← hLQ, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]), Matrix.one_mul]

/-- If `L Lᵀ = Q`, then `Q⁻¹` is positive semidefinite. -/
private theorem posSemidef_inv_of_mul_transpose [DecidableEq ι] (hLQ : L * Lᵀ = Q) :
    Q⁻¹.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hLQ] using
    (Matrix.posSemidef_self_mul_conjTranspose L).inv

/-- The innovation `z_i = (Lᵀ (x - μ))_i` of `x ~ N(μ, Q⁻¹)`, for invertible `L` with
`L Lᵀ = Q`, is standard Gaussian. -/
private theorem hasLaw_innovation [DecidableEq ι] (hdet : IsUnit L.det) (hLQ : L * Lᵀ = Q)
    (μ : ι → ℝ) (i : ι) :
    HasLaw (fun x ↦ ∑ j, L j i * (x j - μ j)) (gaussianReal 0 1) (gaussianLaw μ Q⁻¹) := by
  have hTQ := transpose_mul_inv_eq_inv hdet hLQ
  have hS := posSemidef_inv_of_mul_transpose hLQ
  have h := (hasLaw_toLp_sub_gaussianLaw μ Q⁻¹).inner_multivariateGaussian hS
    (WithLp.toLp 2 fun j ↦ L j i)
  -- The variance `(Lᵀ Q⁻¹ L)_{ii} = (L⁻¹ L)_{ii}` is `1`.
  have hv : (fun j ↦ L j i) ⬝ᵥ Q⁻¹ *ᵥ (fun j ↦ L j i) = 1 := by
    have h1 : (Lᵀ * Q⁻¹ * L) i i = 1 := by
      rw [hTQ, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply_eq]
    rw [← h1, Matrix.dotProduct_mulVec]
    simp [dotProduct, Matrix.vecMul, Matrix.mul_apply]
  have hfun : (fun x ↦ ∑ j, L j i * (x j - μ j)) =
      fun x ↦ inner ℝ (WithLp.toLp 2 fun j ↦ L j i) (WithLp.toLp 2 (x - μ)) := by
    funext x
    simp [PiLp.inner_apply, mul_comm]
  rw [hfun]
  simpa only [inner_zero_right, WithLp.ofLp_toLp, hv, Real.toNNReal_one] using h

/-- For lower-triangular invertible `L` with `L Lᵀ = Q`, the innovation `z_i = (Lᵀ (x - μ))_i` of
`x ~ N(μ, Q⁻¹)` is independent of the coordinates `x_j`, `j > i`: their covariance
`(Lᵀ Q⁻¹)_{ij} = (L⁻¹)_{ij}` vanishes. -/
private theorem indepFun_innovation_future [LinearOrder ι] (hL : L.IsLowerTriangular)
    (hdet : IsUnit L.det) (hLQ : L * Lᵀ = Q) (μ : ι → ℝ) (i : ι) :
    IndepFun (fun x ↦ ∑ j, L j i * (x j - μ j)) ({j | i < j} : Finset ι).restrict
      (gaussianLaw μ Q⁻¹) := by
  set F : Finset ι := {j | i < j}
  let := L.invertibleOfIsUnitDet hdet
  have hTQ := transpose_mul_inv_eq_inv hdet hLQ
  have hS := posSemidef_inv_of_mul_transpose hLQ
  have hLinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  let A : Matrix Unit ι ℝ := Matrix.of fun _ j ↦ L j i
  let B : Matrix F ι ℝ := (1 : Matrix ι ι ℝ).submatrix (↑) id
  have hAB : A * Q⁻¹ * Bᵀ = 0 := by
    ext u f
    have h : (Lᵀ * Q⁻¹) i f = 0 := by
      rw [hTQ]
      exact hLinv (OrderDual.toDual_lt_toDual.2 (mem_filter.1 f.property).2)
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using h
  have h := ((indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS
    (hasLaw_toLp_sub_gaussianLaw μ Q⁻¹) A B).2 hAB).comp
    (φ := fun v ↦ v ()) (ψ := fun v (f : F) ↦ v f + μ f) (by fun_prop) (by fun_prop)
  have hZ : (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
      (fun x ↦ A.toEuclideanLin (WithLp.toLp 2 (x - μ))) = fun x ↦ ∑ j, L j i * (x j - μ j) := by
    funext x
    simp [A, Matrix.toLpLin_toLp, Matrix.mulVec, dotProduct, mul_sub]
  have hY : (fun (v : EuclideanSpace ℝ F) (f : F) ↦ v f + μ f) ∘
      (fun x ↦ B.toEuclideanLin (WithLp.toLp 2 (x - μ))) = F.restrict := by
    funext x f
    simp [B, Matrix.toLpLin_toLp, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rwa [hZ, hY] at h

end Innovation

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Conditioning on the future.** Let the sites be linearly ordered and let `Q = L Lᵀ` with `L`
lower triangular and invertible. Under `N(μ, Q⁻¹)`, the conditional law of `x_i` given the
coordinates `x_j`, `j > i`, is `N(μ_i - L_{ii}⁻¹ ∑_{j > i} L_{ji} (x_j - μ_j), L_{ii}⁻²)`, almost
everywhere for the law of those coordinates. -/
theorem condDistrib_gaussianLaw_future {L Q : Matrix ι ι ℝ} (hL : L.IsLowerTriangular)
    (hdet : IsUnit L.det) (hLQ : L * Lᵀ = Q) (μ : ι → ℝ) (i : ι) :
    ∀ᵐ y ∂(gaussianLaw μ Q⁻¹).map ({j | i < j} : Finset ι).restrict,
      condDistrib (fun x : ι → ℝ ↦ x i) ({j | i < j} : Finset ι).restrict (gaussianLaw μ Q⁻¹) y =
        gaussianReal (μ i - (L i i)⁻¹ * ∑ j : ({j | i < j} : Finset ι), L j i * (y j - μ j))
          ((L i i ^ 2)⁻¹).toNNReal := by
  set F : Finset ι := {j | i < j}
  have hLii : L i i ≠ 0 := (hL.det_ne_zero_iff.1 hdet.ne_zero) i
  -- Solving row `i` of `Lᵀ (x - μ) = z` for `x_i` writes `x_i` as a function of its future and
  -- of the innovation `z_i`, which is standard Gaussian and independent of the future.
  let f : (F → ℝ) × ℝ → ℝ := fun p ↦ μ i + (L i i)⁻¹ * (p.2 - ∑ j : F, L j i * (p.1 j - μ j))
  have hsplit : (fun x : ι → ℝ ↦ x i) =
      fun x ↦ f (F.restrict x, ∑ j, L j i * (x j - μ j)) := by
    funext x
    -- Row `i` of `Lᵀ (x - μ)` only involves `x_i` and the future of `i`.
    have hzero (j : ι) (hj : j ∈ univ.erase i) (hjF : j ∉ F) : L j i * (x j - μ j) = 0 := by
      have hji : j < i := lt_of_le_of_ne (not_lt.1 fun h ↦ hjF (mem_filter.2 ⟨mem_univ j, h⟩))
        (ne_of_mem_erase hj)
      rw [hL (OrderDual.toDual_lt_toDual.2 hji), zero_mul]
    rw [← Finset.add_sum_erase _ (fun j ↦ L j i * (x j - μ j)) (mem_univ i),
      ← Finset.sum_subset (fun j hj ↦ mem_erase.2 ⟨(mem_filter.1 hj).2.ne', mem_univ j⟩) hzero,
      ← Finset.sum_coe_sort F fun j ↦ L j i * (x j - μ j)]
    simp only [f, Finset.restrict]
    field_simp
    ring
  have hf : Measurable f := by fun_prop
  rw [hsplit]
  filter_upwards [condDistrib_comp_prodMk_ae_eq_of_indepFun
    (Finset.measurable_restrict _).aemeasurable (hasLaw_innovation hdet hLQ μ i)
    (indepFun_innovation_future hL hdet hLQ μ i) hf] with y hy
  have hfy : (fun u ↦ f (y, u)) =
      fun u ↦ (μ i - (L i i)⁻¹ * ∑ j : F, L j i * (y j - μ j)) + (L i i)⁻¹ * u := by
    funext u
    simp only [f]
    ring
  rw [hy, hfy, gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  congr 1
  ext
  simp [inv_pow, sq_nonneg]

/-- **Conditioning on the future through the Cholesky factor** (Rue–Held, Theorem 2.7). Let `L`
be the lower Cholesky factor of a positive-definite precision `Q` indexed by `Fin n`. Under
`N(μ, Q⁻¹)`, the conditional law of `x_i` given the coordinates `x_j`, `j > i`, is
`N(μ_i - L_{ii}⁻¹ ∑_{j > i} L_{ji} (x_j - μ_j), L_{ii}⁻²)`, almost everywhere for the law of those
coordinates. -/
theorem condDistrib_cholesky_future {n : ℕ} (Q : PosDefMatrix n) (μ : Fin n → ℝ) (i : Fin n) :
    ∀ᵐ y ∂(gaussianLaw μ Q.val⁻¹).map ({j | i < j} : Finset (Fin n)).restrict,
      condDistrib (fun x : Fin n → ℝ ↦ x i) ({j | i < j} : Finset (Fin n)).restrict
          (gaussianLaw μ Q.val⁻¹) y =
        gaussianReal (μ i - ((cholesky Q).val i i)⁻¹ *
            ∑ j : ({j | i < j} : Finset (Fin n)), (cholesky Q).val j i * (y j - μ j))
          (((cholesky Q).val i i ^ 2)⁻¹).toNNReal :=
  condDistrib_gaussianLaw_future (cholesky Q).property.1
    (isUnit_iff_ne_zero.2 <| (cholesky Q).property.1.det_ne_zero_iff.2 fun k ↦
      ((cholesky Q).property.2 k).ne')
    (cholesky_mul_transpose Q) μ i

end TauCeti.Probability
