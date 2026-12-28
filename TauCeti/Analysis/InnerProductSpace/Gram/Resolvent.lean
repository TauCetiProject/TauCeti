/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The resolvent of a Gram matrix

Let `e : ι → E` be a finite family of vectors of an inner product space over `ℝ` or `ℂ`, let
`G = [⟪eᵢ, eⱼ⟫]` be its Gram matrix and let `K = ∑ᵢ eᵢ ⊗ eᵢ` be the operator `x ↦ ∑ᵢ ⟪eᵢ, x⟫ eᵢ`.
The matrix `G = SᴴS` and the operator `K = SSᴴ` come from the same map `S u = ∑ᵢ uᵢ eᵢ`, so if
`1 - K` is invertible then so is `1 - G`, with the inverse `1 + Sᴴ (1 - K)⁻¹ S`. By the matrix
determinant lemma, a perturbation of `1 - G` of small rank changes its determinant by a small
determinant, expressed by the resolvent of the operator `K`:

`det (1 - G + U Vᴴ) = det (1 - G) · det (1 + Vᴴ U + [⟪S Vₖ, (1 - K)⁻¹ (S Uₗ)⟫]ₖₗ)`.

## Main results

* `TauCeti.one_sub_gram_mul_one_add_inner_resolvent`: the inverse of `1 - G`.
* `TauCeti.det_one_sub_gram_add_mul_conjTranspose`: the determinant of a perturbation of `1 - G`.
-/

public section

open InnerProductSpace Matrix
open scoped InnerProductSpace Ring

namespace TauCeti

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The resolvent of a Gram matrix.** If `1 - ∑ᵢ eᵢ ⊗ eᵢ` is invertible, then the inverse of
`1 - [⟪eᵢ, eⱼ⟫]` is `1 + [⟪eᵢ, (1 - ∑ₖ eₖ ⊗ eₖ)⁻¹ eⱼ⟫]`. -/
theorem one_sub_gram_mul_one_add_inner_resolvent (e : ι → E)
    (hK : IsUnit (1 - ∑ i, rankOne 𝕜 (e i) (e i))) :
    (1 - gram 𝕜 e) * (1 + of fun i j ↦ ⟪e i, (1 - ∑ i, rankOne 𝕜 (e i) (e i))⁻¹ʳ (e j)⟫_𝕜) = 1 := by
  set ρ := (1 - ∑ i, rankOne 𝕜 (e i) (e i))⁻¹ʳ with hρ
  have h (x : E) : ρ x = x + ∑ i, ⟪e i, ρ x⟫_𝕜 • e i := by
    have h1 := congr($(Ring.mul_inverse_cancel _ hK) x)
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, sum_apply, rankOne_apply,
      ← hρ] at h1
    exact sub_eq_iff_eq_add.1 h1
  have hR : (of fun i j ↦ ⟪e i, ρ (e j)⟫_𝕜) =
      gram 𝕜 e + gram 𝕜 e * of fun i j ↦ ⟪e i, ρ (e j)⟫_𝕜 := by
    ext i j
    rw [Matrix.add_apply, of_apply, h, inner_add_right, inner_sum, Matrix.mul_apply]
    simp only [gram_apply, of_apply, inner_smul_right]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
  rw [mul_add, mul_one, sub_mul, one_mul, eq_sub_of_add_eq' hR.symm]
  abel

/-- **The determinant of a perturbed Gram matrix.** If `K = ∑ᵢ eᵢ ⊗ eᵢ` and `1 - K` is invertible,
then for matrices `U` and `V` with columns `Uₗ`, `Vₖ` and `S u = ∑ᵢ uᵢ eᵢ`,
`det (1 - G + U Vᴴ) = det (1 - G) det (1 + Vᴴ U + [⟪S Vₖ, (1 - K)⁻¹ (S Uₗ)⟫])`. -/
theorem det_one_sub_gram_add_mul_conjTranspose (e : ι → E)
    (hK : IsUnit (1 - ∑ i, rankOne 𝕜 (e i) (e i))) (U V : Matrix ι κ 𝕜) :
    (1 - gram 𝕜 e + U * Vᴴ).det = (1 - gram 𝕜 e).det *
      (1 + Vᴴ * U + of fun k l ↦ ⟪∑ i, V i k • e i,
        (1 - ∑ i, rankOne 𝕜 (e i) (e i))⁻¹ʳ (∑ i, U i l • e i)⟫_𝕜).det := by
  set R : Matrix ι ι 𝕜 := of fun i j ↦ ⟪e i, (1 - ∑ i, rankOne 𝕜 (e i) (e i))⁻¹ʳ (e j)⟫_𝕜 with hR
  have h : (1 - gram 𝕜 e) * (1 + R) = 1 := one_sub_gram_mul_one_add_inner_resolvent e hK
  have h1 : 1 - gram 𝕜 e + U * Vᴴ = (1 - gram 𝕜 e) * (1 + (1 + R) * U * Vᴴ) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
  have h2 : Vᴴ * (R * U) = of fun k l ↦ ⟪∑ i, V i k • e i,
      (1 - ∑ i, rankOne 𝕜 (e i) (e i))⁻¹ʳ (∑ i, U i l • e i)⟫_𝕜 := by
    ext k l
    simp only [hR, Matrix.mul_apply, conjTranspose_apply, of_apply, map_sum, map_smul, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.star_def]
      ring
  rw [h1, det_mul, det_one_add_mul_comm, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, h2,
    add_assoc]

end TauCeti
