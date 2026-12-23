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

The bound holds over any seminormed ring `𝕜` with `[StarAddMonoid 𝕜]` and `[NormedStarGroup 𝕜]`
and any finite splitting `e : X ⊕ Y ≃ n` on which the sign form is `+1` along `X`.

## Main results

* `TauCeti.frobenius_norm_conjTranspose_submatrix_mul_self_sub_one_le`:
  `‖Bᴴ * B - 1‖ ≤ ‖A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)‖ ^ 2` for
  `B = A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)`.

## References

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.norm_onBlock_gram_sub_one_le` (`DiscreteSeries/Localization.lean`),
  sharpened to the `Y × X` off-diagonal block and generalized to
  `[SeminormedRing 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜]` and any finite splitting
  `e : X ⊕ Y ≃ n`.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : 𝕜))` (`Aᴴ * J * A = J`) and `e : X ⊕ Y ≃ n`
with `ε = +1` on `X`, the Gram deviation `‖Bᴴ * B - 1‖` of `B = A.submatrix (e ∘ Sum.inl)
(e ∘ Sum.inl)` is at most the squared Frobenius norm of the `Y × X` off-diagonal block
`A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)`. -/
theorem frobenius_norm_conjTranspose_submatrix_mul_self_sub_one_le
    {n X Y 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X] [Fintype Y]
    [SeminormedRing 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜] {e : X ⊕ Y ≃ n} {ε : n → ℤˣ}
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
  refine Matrix.frobenius_norm_conjTranspose_mul_diagonal_mul_self_le
    (d := fun y ↦ (ε (e (.inr y)) : 𝕜)) (fun y x ↦ ?_) C
  rcases Int.units_eq_one_or (ε (e (.inr y))) with h | h <;> simp [h]

end TauCeti
