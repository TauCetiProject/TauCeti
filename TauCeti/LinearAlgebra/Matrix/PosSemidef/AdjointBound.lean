/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Operator norm bounds for adjoint-scaling matrices on positive semidefinite forms

Let `G₁ : Matrix m m R` and `G₂ : Matrix n n R` be Hermitian matrices, and suppose
`T : Matrix m n R` and `C : Matrix n m R` satisfy the adjoint relation `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.

* `Matrix.IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose`: `Cᴴ * G₂ * C = c • G₁ᴴ`
  whenever `G₂` is Hermitian, `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`.
* `Matrix.IsHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one` and
  `Matrix.IsHermitian.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one`: `C` pulls back the
  Hermitian form `G₂` to `c` times `G₁ᴴ` (and to `c` times `G₁` when `G₁` is Hermitian).
* `Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one`: over any `[RCLike 𝕜]`,
  for any matrix `G₁`, positive semidefinite `G₂`, and `max 0 (RCLike.re c) ≤ M`,
  Cauchy–Schwarz for the positive semidefinite form `G₂` yields
  `RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ)` for every
  `ξ : n → 𝕜`.

## Provenance

Adapted and generalized from `New.GL.weylNormSq_mulVec_eq_mul_of_adjoint_mul_eq_smul` and
`New.GL.weylNormSq_mulVec_le_of_adjoint_mul_eq_smul` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from dual Weyl module Gram matrices over `ℂ` to arbitrary Hermitian/positive
semidefinite forms over commutative star semirings and `RCLike` fields.
-/

public section

open Matrix
open scoped ComplexOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Matrix pullback identity for an adjoint with `T * C = c • 1`.**
If `G₂` is Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and
`T * C = c • 1`, then `Cᴴ * G₂ * C = c • G₁ᴴ`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose
    {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) :
    Cᴴ * G₂ * C = c • G₁ᴴ := by
  have hCG : Cᴴ * G₂ = G₁ᴴ * T := by
    simpa only [conjTranspose_mul, hG₂.eq, conjTranspose_conjTranspose] using congrArg (·ᴴ) hGC
  rw [hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]

/-- **Pullback of a Hermitian form under an adjoint with `T * C = c • 1`.**
If `G₂` is Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`,
then `star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ᴴ *ᵥ y)`. -/
theorem IsHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one
    {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (y : m → R) :
    star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ᴴ *ᵥ y) := by
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec,
    hG₂.conjTranspose_mul_mul_eq_smul_conjTranspose hGC hTC, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- **Scaling of a Hermitian form under an adjoint with `T * C = c • 1`.**
If `G₁` and `G₂` are Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and
`T * C = c • 1`, then `C` scales the quadratic form by `c`. -/
theorem IsHermitian.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one
    {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (y : m → R) :
    star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ *ᵥ y) := by
  rw [hG₂.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one hGC hTC, hG₁.eq]

/-- **Operator norm bound for positive semidefinite forms when `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.** For any matrix `G₁`, positive semidefinite `G₂`, and
`max 0 (RCLike.re c) ≤ M`, `RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * ‖ξ‖²_{G₂}` for
every `ξ : n → 𝕜`. -/
theorem PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one
    {𝕜 : Type*} [RCLike 𝕜] [DecidableEq m]
    {G₁ : Matrix m m 𝕜} {G₂ : Matrix n n 𝕜} (hG₂ : G₂.PosSemidef)
    {T : Matrix m n 𝕜} {C : Matrix n m 𝕜} {c : 𝕜} {M : ℝ}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (hM : max 0 (RCLike.re c) ≤ M)
    (ξ : n → 𝕜) :
    RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ) := by
  set z : 𝕜 := star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)
  set r : ℝ := RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ)
  have hr : 0 ≤ r := hG₂.re_dotProduct_nonneg ξ
  rcases le_or_gt (RCLike.re z) 0 with ht | ht
  · exact ht.trans (mul_nonneg ((le_max_left 0 _).trans hM) hr)
  · let V : Matrix n (Fin 2) 𝕜 := Matrix.of fun i j ↦ ![ξ, C *ᵥ (T *ᵥ ξ)] j i
    have hK : (Vᴴ * G₂ * V).PosSemidef := hG₂.conjTranspose_mul_mul_same V
    have hK_apply (a b : Fin 2) :
        (Vᴴ * G₂ * V) a b =
          star (![ξ, C *ᵥ (T *ᵥ ξ)] a) ⬝ᵥ G₂ *ᵥ (![ξ, C *ᵥ (T *ᵥ ξ)] b) := by
      have hcol (j : Fin 2) : V.col j = ![ξ, C *ᵥ (T *ᵥ ξ)] j := by ext i; simp [V]
      rw [Matrix.conjTranspose_mul_mul_apply, hcol, hcol]
    have h01 : (Vᴴ * G₂ * V) 0 1 = z := by
      rw [hK_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq hGC.symm ξ (T *ᵥ ξ)]
    have h11 : (Vᴴ * G₂ * V) 1 1 = c * star z := by
      rw [hK_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        hG₂.isHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one hGC hTC]
      congr 1; symm
      dsimp only [z]; rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
    have him : RCLike.im (c * star z) = 0 := by
      rw [← h11, hK_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hG₂.isHermitian.im_star_dotProduct_mulVec_self _
    have hre_mul : RCLike.re c * RCLike.normSq z = RCLike.re (c * star z) * RCLike.re z := by
      simp only [← starRingEnd_apply, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im] at him
      simp only [← starRingEnd_apply, RCLike.normSq_apply, RCLike.mul_re, RCLike.conj_re,
        RCLike.conj_im]
      linear_combination -RCLike.im z * him
    have hcs := hK.normSq_le 0 1
    simp only [h01, h11, hK_apply, Matrix.cons_val_zero] at hcs
    have hnorm_pos : 0 < RCLike.normSq z :=
      (RCLike.normSq_apply z).symm ▸ add_pos_of_pos_of_nonneg (mul_pos ht ht) (mul_self_nonneg _)
    have hcs' : RCLike.re z * RCLike.normSq z ≤ (RCLike.re c * r) * RCLike.normSq z := by
      nlinarith [mul_le_mul_of_nonneg_left hcs ht.le, hre_mul]
    exact (le_of_mul_le_mul_right hcs' hnorm_pos).trans
      (mul_le_mul_of_nonneg_right ((le_max_right 0 _).trans hM) hr)

end Matrix
