/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gram deviation of a positive-signature principal submatrix

For `A : Matrix n n 𝕜` over `[SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]` preserving
`J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`) and `e : X ⊕ Y ≃ n` with `ε = +1` on `X`,
`‖Bᴴ * B - 1‖ ≤ ‖diagonal (fun i ↦ (e.symm i).elim (fun _ ↦ 0) (fun _ ↦ 1)) * (A - 1)‖ ^ 2`
for `B = A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)`.

## Main results

* `TauCeti.frobenius_norm_submatrix_conjTranspose_mul_self_sub_one_le`: Frobenius Gram-deviation
  bound for `B = A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)`.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_onBlock_gram_sub_one_le` (`DiscreteSeries/Localization.lean`).
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

private theorem frobenius_norm_submatrix_conjTranspose_mul_diagonal_mul_le
    {n X Y 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype X] [Fintype Y]
    [SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜] (e : X ⊕ Y ≃ n) (ε : n → ℤˣ)
    (W : Matrix n n 𝕜) :
    ‖(Wᴴ * (Matrix.diagonal (fun i ↦ (ε i : 𝕜)) * W)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)‖ ≤
      ‖W‖ ^ 2 := by
  let J : Matrix n n 𝕜 := Matrix.diagonal fun i ↦ (ε i : 𝕜)
  have h_J (k j : n) : ‖(J * W) k j‖ = ‖W k j‖ := by
    rcases Int.units_eq_one_or (ε k) with h | h <;> simp [J, h]
  have h_entry (x₁ x₂ : X) : ‖(Wᴴ * (J * W)) (e (.inl x₁)) (e (.inl x₂))‖ ^ 2 ≤
      (∑ k : n, ‖W k (e (.inl x₁))‖ ^ 2) * ∑ k : n, ‖W k (e (.inl x₂))‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
      (norm_mul_le _ _).trans_eq <| by rw [conjTranspose_apply, norm_star, h_J]
  have h_sum_le : ∑ x : X, ∑ k : n, ‖W k (e (.inl x))‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm (f := fun k j ↦ ‖W k j‖ ^ 2),
      ← e.sum_comp (fun j ↦ ∑ k : n, ‖W k j‖ ^ 2), Fintype.sum_sum_type]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun y _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖W k (e (.inr y))‖
  rw [← sq_le_sq₀ (norm_nonneg _) (sq_nonneg _), Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  simp only [submatrix_apply, Function.comp_apply]
  refine le_trans (Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ h_entry x₁ x₂) ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    h_sum_le 2

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`) and `e : X ⊕ Y ≃ n`
with `ε = +1` on `X`, the Gram deviation `‖Bᴴ * B - 1‖` of `B = A.submatrix (e ∘ Sum.inl)
(e ∘ Sum.inl)` is at most the squared Frobenius norm of the `Y`-indexed rows of `A - 1`. -/
theorem frobenius_norm_submatrix_conjTranspose_mul_self_sub_one_le
    {n X Y 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] [Fintype Y]
    [SeminormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜] (e : X ⊕ Y ≃ n) {ε : n → ℤˣ}
    (hε : ∀ x : X, ε (e (.inl x)) = 1) {A : Matrix n n 𝕜}
    (hA : Aᴴ * Matrix.diagonal (fun i ↦ (ε i : 𝕜)) * A = Matrix.diagonal (fun i ↦ (ε i : 𝕜))) :
    ‖(A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))ᴴ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) - 1‖ ≤
      ‖Matrix.diagonal (fun i ↦ (e.symm i).elim (fun _ ↦ (0 : 𝕜)) (fun _ ↦ 1)) * (A - 1)‖ ^ 2 := by
  let J : Matrix n n 𝕜 := Matrix.diagonal fun i ↦ (ε i : 𝕜)
  let W : Matrix n n 𝕜 :=
    Matrix.diagonal (fun i ↦ (e.symm i).elim (fun _ ↦ (0 : 𝕜)) (fun _ ↦ 1)) * (A - 1)
  have hW_on (x : X) (i : n) : W (e (.inl x)) i = 0 := by simp [W]
  have hW_off (y : Y) (x : X) : W (e (.inr y)) (e (.inl x)) = A (e (.inr y)) (e (.inl x)) := by
    simp [W]
  have h_split : (Aᴴ * (J * A)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) =
      (A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))ᴴ * A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) +
        (Wᴴ * (J * W)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by
    ext x₁ x₂
    simp only [submatrix_apply, Function.comp_apply, Matrix.add_apply, J]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, submatrix_apply, Function.comp_apply, diagonal_mul,
      ← e.sum_comp, Fintype.sum_sum_type, hε, hW_on, hW_off, Units.val_one, Int.cast_one,
      one_mul, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have h_one : J.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = 1 := by
    ext x₁ x₂
    simp [J, hε, Matrix.one_apply, diagonal_apply]
  rw [Matrix.mul_assoc] at hA
  rw [hA, h_one] at h_split
  rw [h_split, sub_add_cancel_left, norm_neg]
  exact frobenius_norm_submatrix_conjTranspose_mul_diagonal_mul_le e ε W

end TauCeti
