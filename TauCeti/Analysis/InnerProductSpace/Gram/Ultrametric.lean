/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.Matrix.Ultra.Basic

/-!
# Ultrametric bounds for Gram determinants

Given two finite families `x, y : ι → E` in an inner product space over `𝕜` (`ℝ` or `ℂ`) and square
change-of-family matrices `U, V : Matrix ι ι 𝕜`, the determinant of the inner-product matrix
`i, k ↦ ⟪∑ j, U i j • x j, ∑ j, V k j • y j⟫_𝕜` factors as
`starRingEnd 𝕜 U.det * det (of fun i j ↦ ⟪x i, y j⟫_𝕜) * V.det` (`Matrix.det_of_inner_sum_smul`).

Pushing this identity through a ring homomorphism `φ : 𝕜 →+* F` into an ultrametric seminormed
commutative ring `F` with `‖1‖ = 1` and applying `Matrix.norm_det_le_prod_mul_prod` yields two-sided
ultrametric bounds on `‖φ (starRingEnd 𝕜 U.det * det (of ⟪x i, y j⟫) * V.det)‖` and, when `F` also
has a multiplicative norm (`NormMulClass F`), on the product of norms
`‖φ (starRingEnd 𝕜 U.det)‖ * ‖φ (gram 𝕜 x).det‖ * ‖φ V.det‖`. In particular, if all transformed
inner products have norm at most `1` under `φ`, then this product of norms is at most `1`
(`Matrix.norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le_one`).

## Main results

* `Matrix.det_of_inner_sum_smul` and `Matrix.det_of_inner_sum_smul_same`: determinant factorization
  for the inner-product matrix of two linearly transformed families.
* `Matrix.norm_map_det_gram_le`: two-sided ultrametric bound on `‖φ (gram 𝕜 x).det‖`.
* `Matrix.norm_map_star_det_mul_det_of_inner_mul_det_le`: two-sided ultrametric bound on
  `‖φ (starRingEnd 𝕜 U.det * (of fun i j ↦ ⟪x i, y j⟫_𝕜).det * V.det)‖` over any ultrametric
  seminormed commutative ring with `‖1‖ = 1`.
* `Matrix.norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le` and
  `Matrix.norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le_one`: factored norm bounds
  over an ultrametric seminormed commutative ring with `[NormOneClass F] [NormMulClass F]`.

## Provenance

Adapted and generalized (from `ℂ` to arbitrary `RCLike 𝕜`, from unit bounds `≤ 1` to arbitrary
two-sided bounds `c i * d k`, and from `NormedField` to ultrametric `[SeminormedCommRing F]`
`[NormOneClass F]` with `[NormMulClass F]` only for splitting the product of norms) from
`New.norm_det_mul_det_gram_mul_det_le_one` in
`grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped InnerProductSpace

namespace Matrix

section Determinant

variable {ι 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- The determinant of the inner-product matrix of two linearly transformed families `U • x` and
`V • y` factors as `starRingEnd 𝕜 U.det * det (of fun i j ↦ ⟪x i, y j⟫_𝕜) * V.det`. -/
theorem det_of_inner_sum_smul (U V : Matrix ι ι 𝕜) (x y : ι → E) :
    (of fun i k ↦ ⟪∑ j, U i j • x j, ∑ j, V k j • y j⟫_𝕜).det =
      starRingEnd 𝕜 U.det * (of fun i j ↦ ⟪x i, y j⟫_𝕜).det * V.det := by
  have hconj : (U.map (starRingEnd 𝕜)).det = starRingEnd 𝕜 U.det :=
    (det_transpose Uᴴ).trans (det_conjTranspose U)
  rw [of_inner_sum_smul, det_mul, det_mul, det_transpose, hconj]

/-- The determinant of the inner-product matrix of two linear transformations `U • x` and `V • x`
of the same family `x` factors as `starRingEnd 𝕜 U.det * (gram 𝕜 x).det * V.det`. -/
theorem det_of_inner_sum_smul_same (U V : Matrix ι ι 𝕜) (x : ι → E) :
    (of fun i k ↦ ⟪∑ j, U i j • x j, ∑ j, V k j • x j⟫_𝕜).det =
      starRingEnd 𝕜 U.det * (gram 𝕜 x).det * V.det := by
  rw [gram, det_of_inner_sum_smul]

end Determinant

section UltrametricGram

variable {ι 𝕜 E F : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜] [Inner 𝕜 E]
  [SeminormedCommRing F] [NormOneClass F] [IsUltrametricDist F]

/-- Two-sided ultrametric bound on the image of a Gram determinant under a ring homomorphism
`φ : 𝕜 →+* F` into an ultrametric seminormed commutative ring with `‖1‖ = 1`. -/
theorem norm_map_det_gram_le (φ : 𝕜 →+* F) {x : ι → E} {c d : ι → ℝ}
    (h : ∀ i k, ‖φ ⟪x i, x k⟫_𝕜‖ ≤ c i * d k) :
    ‖φ (gram 𝕜 x).det‖ ≤ (∏ i, c i) * ∏ k, d k := by
  rw [φ.map_det]
  exact norm_det_le_prod_mul_prod fun i k ↦ by
    simpa only [RingHom.mapMatrix_apply, map_apply, gram_apply] using h i k

end UltrametricGram

section UltrametricRing

variable {ι 𝕜 E F : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [SeminormedCommRing F] [NormOneClass F] [IsUltrametricDist F]

/-- Two-sided ultrametric bound on `‖φ (starRingEnd 𝕜 U.det * det (of ⟪x i, y j⟫) * V.det)‖` when
the transformed inner products `⟪∑ j, U i j • x j, ∑ j, V k j • y j⟫_𝕜` have image norms bounded by
`c i * d k` in an ultrametric seminormed commutative ring `F` with `‖1‖ = 1`. -/
theorem norm_map_star_det_mul_det_of_inner_mul_det_le (φ : 𝕜 →+* F) {U V : Matrix ι ι 𝕜}
    {x y : ι → E} {c d : ι → ℝ}
    (h : ∀ i k, ‖φ ⟪∑ j, U i j • x j, ∑ j, V k j • y j⟫_𝕜‖ ≤ c i * d k) :
    ‖φ (starRingEnd 𝕜 U.det * (of fun i j ↦ ⟪x i, y j⟫_𝕜).det * V.det)‖ ≤
      (∏ i, c i) * ∏ k, d k := by
  rw [← det_of_inner_sum_smul U V x y, φ.map_det]
  exact norm_det_le_prod_mul_prod fun i k ↦ by
    simpa only [RingHom.mapMatrix_apply, map_apply, of_apply] using h i k

end UltrametricRing

section UltrametricNormMul

variable {ι 𝕜 E F : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [SeminormedCommRing F] [NormOneClass F] [NormMulClass F]
  [IsUltrametricDist F]

/-- Two-sided ultrametric bound on `‖φ (starRingEnd 𝕜 U.det)‖ * ‖φ (gram 𝕜 x).det‖ * ‖φ V.det‖`
over an ultrametric seminormed commutative ring `F` with `[NormOneClass F] [NormMulClass F]`. -/
theorem norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le (φ : 𝕜 →+* F)
    {U V : Matrix ι ι 𝕜} {x : ι → E} {c d : ι → ℝ}
    (h : ∀ i k, ‖φ ⟪∑ j, U i j • x j, ∑ j, V k j • x j⟫_𝕜‖ ≤ c i * d k) :
    ‖φ (starRingEnd 𝕜 U.det)‖ * ‖φ (gram 𝕜 x).det‖ * ‖φ V.det‖ ≤
      (∏ i, c i) * ∏ k, d k := by
  simpa only [map_mul, norm_mul, gram] using
    norm_map_star_det_mul_det_of_inner_mul_det_le (y := x) φ h

/-- If the transformed inner products `⟪∑ j, U i j • x j, ∑ j, V k j • x j⟫_𝕜` all have norm at
most `1` under a ring homomorphism `φ : 𝕜 →+* F` into an ultrametric seminormed commutative ring
`F` with `[NormOneClass F] [NormMulClass F]`, then
`‖φ (starRingEnd 𝕜 U.det)‖ * ‖φ (gram 𝕜 x).det‖ * ‖φ V.det‖ ≤ 1`. -/
theorem norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le_one (φ : 𝕜 →+* F)
    {U V : Matrix ι ι 𝕜} {x : ι → E}
    (h : ∀ i k, ‖φ ⟪∑ j, U i j • x j, ∑ j, V k j • x j⟫_𝕜‖ ≤ 1) :
    ‖φ (starRingEnd 𝕜 U.det)‖ * ‖φ (gram 𝕜 x).det‖ * ‖φ V.det‖ ≤ 1 := by
  simpa only [Finset.prod_const_one, mul_one] using
    norm_map_star_det_mul_norm_map_det_gram_mul_norm_map_det_le (c := fun _ ↦ 1) (d := fun _ ↦ 1) φ
      (fun i k ↦ by simpa only [one_mul] using h i k)

end UltrametricNormMul

end Matrix
