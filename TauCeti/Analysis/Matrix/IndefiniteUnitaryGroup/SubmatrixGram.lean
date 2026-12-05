/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gram deviation of a positive-signature principal submatrix

A matrix `A` in an indefinite unitary group `U(p, q)` whose off-diagonal block `C` coupling the
negative- and positive-signature subspaces is small in Frobenius norm has a nearly unitary
positive-signature principal block `B`: its Gram deviation `‖Bᴴ * B - 1‖` is bounded quadratically
by `‖C‖ ^ 2`. This quadratic control is used to localise elements of `U(p, q)` near the maximal
compact subgroup `U(p) × U(q)`.

Both the sign-twisted Gram norm bound `‖Cᴴ * diagonal δ * C‖ ≤ ‖C‖ ^ 2` and the resulting
principal-submatrix Gram deviation bound hold over any seminormed star ring `𝕜` with
`[NormedStarGroup 𝕜]` and any finite splitting `e : X ⊕ Y ≃ n` on which the sign form is `+1`
along `X`.

## Main results

* `TauCeti.frobenius_norm_conjTranspose_mul_diagonal_mul_self_le`:
  `‖Cᴴ * Matrix.diagonal (fun i ↦ (δ i : 𝕜)) * C‖ ≤ ‖C‖ ^ 2` for rectangular `C : Matrix m l 𝕜`
  and signs `δ : m → ℤˣ`.
* `TauCeti.frobenius_norm_submatrix_conjTranspose_mul_self_sub_one_le`:
  `‖Bᴴ * B - 1‖ ≤ ‖A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)‖ ^ 2` for
  `B = A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)`.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_onBlock_gram_sub_one_le` (`DiscreteSeries/Localization.lean`),
  sharpened to the `Y × X` off-diagonal block and generalized to
  `[SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]` and any finite splitting `e : X ⊕ Y ≃ n`.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

/-- For any rectangular matrix `C : Matrix m l 𝕜` over a seminormed star ring `𝕜` with
`[NormedStarGroup 𝕜]` and any sign vector `δ : m → ℤˣ`, the Frobenius norm of the sign-twisted
Gram matrix `Cᴴ * diagonal (fun i ↦ (δ i : 𝕜)) * C` is at most `‖C‖ ^ 2`. -/
theorem frobenius_norm_conjTranspose_mul_diagonal_mul_self_le
    {m l 𝕜 : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]
    (δ : m → ℤˣ) (C : Matrix m l 𝕜) :
    ‖Cᴴ * Matrix.diagonal (fun i ↦ (δ i : 𝕜)) * C‖ ≤ ‖C‖ ^ 2 := by
  let J : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ (δ i : 𝕜)
  have h_J (k j : _) : ‖(J * C) k j‖ = ‖C k j‖ := by
    rcases Int.units_eq_one_or (δ k) with h | h <;> simp [J, h]
  have h_entry (i j : l) : ‖(Cᴴ * (J * C)) i j‖ ^ 2 ≤
      (∑ k : m, ‖C k i‖ ^ 2) * ∑ k : m, ‖C k j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
      (norm_mul_le _ _).trans_eq <| by rw [conjTranspose_apply, norm_star, h_J]
  rw [← sq_le_sq₀ (norm_nonneg _) (sq_nonneg _), Matrix.mul_assoc,
    Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_entry i j) ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  rw [Finset.sum_comm (f := fun i k ↦ ‖C k i‖ ^ 2), ← Matrix.frobenius_norm_sq_eq_sum_norm_sq]

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`) and `e : X ⊕ Y ≃ n`
with `ε = +1` on `X`, the Gram deviation `‖Bᴴ * B - 1‖` of `B = A.submatrix (e ∘ Sum.inl)
(e ∘ Sum.inl)` is at most the squared Frobenius norm of the `Y × X` off-diagonal block
`A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)`. -/
theorem frobenius_norm_submatrix_conjTranspose_mul_self_sub_one_le
    {n X Y 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] [Fintype Y]
    [SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜] (e : X ⊕ Y ≃ n) {ε : n → ℤˣ}
    (hε : ∀ x : X, ε (e (.inl x)) = 1) {A : Matrix n n 𝕜}
    (hA : Aᴴ * Matrix.diagonal (fun i ↦ (ε i : 𝕜)) * A = Matrix.diagonal (fun i ↦ (ε i : 𝕜))) :
    ‖(A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))ᴴ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) - 1‖ ≤
      ‖A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)‖ ^ 2 := by
  classical
  let J : Matrix n n 𝕜 := Matrix.diagonal fun i ↦ (ε i : 𝕜)
  let B : Matrix X X 𝕜 := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let C : Matrix Y X 𝕜 := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let JY : Matrix Y Y 𝕜 := Matrix.diagonal fun y ↦ (ε (e (.inr y)) : 𝕜)
  have h_split : (Aᴴ * (J * A)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) =
      Bᴴ * B + Cᴴ * (JY * C) := by
    ext x₁ x₂
    simp only [submatrix_apply, Function.comp_apply, Matrix.add_apply, J, JY]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, submatrix_apply, Function.comp_apply, diagonal_mul,
      ← e.sum_comp, Fintype.sum_sum_type, hε, B, C, Units.val_one, Int.cast_one, one_mul]
  have h_one : J.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = 1 := by
    ext x₁ x₂
    simp [J, hε, Matrix.one_apply, diagonal_apply]
  rw [Matrix.mul_assoc] at hA
  rw [hA, h_one] at h_split
  have h_diff : Bᴴ * B - 1 = -(Cᴴ * (JY * C)) := by rw [h_split, sub_add_cancel_left]
  rw [h_diff, norm_neg, ← Matrix.mul_assoc]
  exact frobenius_norm_conjTranspose_mul_diagonal_mul_self_le (fun y ↦ ε (e (.inr y))) C

end TauCeti
