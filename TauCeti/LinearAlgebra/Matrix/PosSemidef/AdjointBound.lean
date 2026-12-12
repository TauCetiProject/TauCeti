/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Operator norm bounds for adjoint-scaling matrices on positive semidefinite forms

Let `G₁ : Matrix m m R` and `G₂ : Matrix n n R` be Hermitian matrices, and suppose
`T : Matrix m n R` and `C : Matrix n m R` satisfy the adjoint relation `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.

* `Matrix.IsHermitian.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one`: `C` scales the Hermitian
  form by `c`, i.e. `star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ *ᵥ y)`.
* `Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one`: over any `[RCLike 𝕜]`,
  when `G₁` is Hermitian, `G₂` is positive semidefinite, and `max 0 (RCLike.re c) ≤ M`,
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

/-- **Scaling of a Hermitian form under an adjoint with `T * C = c • 1`.**
If `G₁` and `G₂` are Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and
`T * C = c • 1`, then `C` scales the quadratic form by `c`. -/
theorem IsHermitian.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one
    {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₁ : G₁.IsHermitian) (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (y : m → R) :
    star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ *ᵥ y) := by
  have hCG : Cᴴ * G₂ = G₁ * T := by
    have h := congrArg (·ᴴ) hGC
    rwa [conjTranspose_mul, conjTranspose_mul, hG₂.eq, hG₁.eq,
      conjTranspose_conjTranspose] at h
  have hCGC : Cᴴ * G₂ * C = c • G₁ := by
    rw [hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, hCGC, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- **Operator norm bound for positive semidefinite forms when `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.** If `G₁` is Hermitian, `G₂` is positive semidefinite, and
`max 0 (RCLike.re c) ≤ M`, then `‖T *ᵥ ξ‖²_{G₁} ≤ M * ‖ξ‖²_{G₂}` for every `ξ : n → 𝕜`. -/
theorem PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one
    {𝕜 : Type*} [RCLike 𝕜] [DecidableEq m]
    {G₁ : Matrix m m 𝕜} {G₂ : Matrix n n 𝕜} (hG₁ : G₁.IsHermitian) (hG₂ : G₂.PosSemidef)
    {T : Matrix m n 𝕜} {C : Matrix n m 𝕜} {c : 𝕜} {M : ℝ}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (hM : max 0 (RCLike.re c) ≤ M)
    (ξ : n → 𝕜) :
    RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ) := by
  set t : ℝ := RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ))
  set r : ℝ := RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ)
  have hr : 0 ≤ r := hG₂.re_dotProduct_nonneg ξ
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans (mul_nonneg ((le_max_left 0 _).trans hM) hr)
  · have ht_eq : star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ) = (t : 𝕜) := by
      have him : RCLike.im (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) = 0 :=
        RCLike.conj_eq_iff_im.mp (by
          rw [starRingEnd_apply]
          calc star (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ))
              = star (G₁ *ᵥ (T *ᵥ ξ)) ⬝ᵥ (T *ᵥ ξ) := by
                rw [star_dotProduct, star_star, dotProduct_comm]
            _ = star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ) := by
                rw [star_mulVec, hG₁.eq, ← dotProduct_mulVec])
      exact RCLike.ext (by simp [t]) (by simp only [RCLike.ofReal_im, him])
    let V : Matrix n (Fin 2) 𝕜 := Matrix.of fun i j ↦ ![ξ, C *ᵥ (T *ᵥ ξ)] j i
    have hK : (Vᴴ * G₂ * V).PosSemidef := hG₂.conjTranspose_mul_mul_same V
    have hK_apply (a b : Fin 2) :
        (Vᴴ * G₂ * V) a b =
          star (![ξ, C *ᵥ (T *ᵥ ξ)] a) ⬝ᵥ G₂ *ᵥ (![ξ, C *ᵥ (T *ᵥ ξ)] b) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct, mulVec, V, Matrix.conjTranspose_apply, Matrix.of_apply,
        Pi.star_apply, Matrix.mul_apply]
    have h01 : (Vᴴ * G₂ * V) 0 1 = (t : 𝕜) := by
      rw [hK_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        ← Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq hGC.symm ξ (T *ᵥ ξ), ht_eq]
    have h11 : (Vᴴ * G₂ * V) 1 1 = c * (t : 𝕜) := by
      rw [hK_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        hG₁.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one hG₂.isHermitian hGC hTC (T *ᵥ ξ),
        ht_eq]
    have hcs := hK.normSq_le 0 1
    simp only [h01, h11, hK_apply, Matrix.cons_val_zero, RCLike.normSq_apply,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, add_zero, sub_zero] at hcs
    have hcs' : t * t ≤ (RCLike.re c * r) * t := by
      rwa [← mul_assoc, mul_comm r (RCLike.re c)] at hcs
    exact (le_of_mul_le_mul_right hcs' ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_right 0 _).trans hM) hr)

end Matrix
