/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith

/-!
# Operator norm bounds for adjoint-scaling matrices on positive semidefinite forms

Let `G₁ : Matrix m m ℂ` and `G₂ : Matrix n n ℂ` be positive semidefinite Hermitian matrices, and
suppose `T : Matrix m n ℂ` and `C : Matrix n m ℂ` satisfy the adjoint relation `G₂ * C = Tᴴ * G₁`
and `T * C = c • 1`.

* `Matrix.PosSemidef.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one`: `C` scales the Hermitian
  form by `c`, i.e. `star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ *ᵥ y)`.
* `Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one`: if `v` is a
  `G₁`-unit vector with `(star (C *ᵥ v) ⬝ᵥ G₂ *ᵥ (C *ᵥ v)).re ≤ M`, then by Cauchy–Schwarz for the
  positive semidefinite form `G₂`,
  `(star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)).re ≤ M * (star ξ ⬝ᵥ G₂ *ᵥ ξ).re` for every `ξ : n → ℂ`.

## Provenance

Adapted and generalized from `New.GL.weylNormSq_mulVec_eq_mul_of_adjoint_mul_eq_smul` and
`New.GL.weylNormSq_mulVec_le_of_adjoint_mul_eq_smul` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from dual Weyl module Gram matrices and real matrices `T` to arbitrary complex positive
semidefinite matrices `G₁`, `G₂` and complex matrices `T`, `C` with `G₂ * C = Tᴴ * G₁`.
-/

public section

open scoped ComplexOrder

namespace Matrix.PosSemidef

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Scaling of a positive semidefinite Hermitian form under an adjoint with `T * C = c • 1`.**
If `G₁` and `G₂` are positive semidefinite, `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`, then `C`
scales the quadratic form by `c`. -/
theorem star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one [DecidableEq m]
    {G₁ : Matrix m m ℂ} {G₂ : Matrix n n ℂ} (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef)
    {T : Matrix m n ℂ} {C : Matrix n m ℂ} {c : ℂ}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (y : m → ℂ) :
    star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ *ᵥ y) := by
  have hCG : (G₂ * C)ᴴ = (Tᴴ * G₁)ᴴ := congrArg (·ᴴ) hGC
  rw [conjTranspose_mul, conjTranspose_mul, hG₂.isHermitian.eq, hG₁.isHermitian.eq,
    conjTranspose_conjTranspose] at hCG
  have hCGC : Cᴴ * (G₂ * C) = c • G₁ := by
    rw [← Matrix.mul_assoc, hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hCGC,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Operator norm bound for positive semidefinite forms when `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.** If `v` is a `G₁`-unit vector with `‖C *ᵥ v‖²_{G₂} ≤ M`, then
`‖T *ᵥ ξ‖²_{G₁} ≤ M * ‖ξ‖²_{G₂}` for every `ξ : n → ℂ`. -/
theorem re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one [DecidableEq m]
    {G₁ : Matrix m m ℂ} {G₂ : Matrix n n ℂ} (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef)
    {T : Matrix m n ℂ} {C : Matrix n m ℂ} {c : ℂ} {M : ℝ}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) {v : m → ℂ}
    (hv : (star v ⬝ᵥ G₁ *ᵥ v).re = 1) (hM : (star (C *ᵥ v) ⬝ᵥ G₂ *ᵥ (C *ᵥ v)).re ≤ M)
    (ξ : n → ℂ) :
    (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)).re ≤ M * (star ξ ⬝ᵥ G₂ *ᵥ ξ).re := by
  have hreal₁ (y : m → ℂ) : star y ⬝ᵥ G₁ *ᵥ y = ((star y ⬝ᵥ G₁ *ᵥ y).re : ℂ) :=
    Complex.ext rfl (by
      simpa using (Complex.nonneg_iff.mp (hG₁.dotProduct_mulVec_nonneg y)).right.symm)
  have hreal₂ (x : n → ℂ) : star x ⬝ᵥ G₂ *ᵥ x = ((star x ⬝ᵥ G₂ *ᵥ x).re : ℂ) :=
    Complex.ext rfl (by
      simpa using (Complex.nonneg_iff.mp (hG₂.dotProduct_mulVec_nonneg x)).right.symm)
  set s : ℝ := (star (C *ᵥ v) ⬝ᵥ G₂ *ᵥ (C *ᵥ v)).re
  set t : ℝ := (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)).re
  set r : ℝ := (star ξ ⬝ᵥ G₂ *ᵥ ξ).re
  have hc : c = (s : ℂ) := by
    have h1 := hG₁.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one hG₂ hGC hTC v
    rw [hreal₁ v, hv, Complex.ofReal_one, mul_one, hreal₂ (C *ᵥ v)] at h1; exact h1.symm
  have hpair : star ξ ⬝ᵥ G₂ *ᵥ (C *ᵥ (T *ᵥ ξ)) = (t : ℂ) := by
    rw [mulVec_mulVec, mulVec_mulVec, hGC, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec, hreal₁ (T *ᵥ ξ)]
  have hpair' : star (C *ᵥ (T *ᵥ ξ)) ⬝ᵥ G₂ *ᵥ ξ = (t : ℂ) := by
    have h := congrArg star hpair
    rwa [star_dotProduct, star_star, star_mulVec, hG₂.isHermitian.eq, ← dotProduct_mulVec,
      Complex.star_def, Complex.conj_ofReal] at h
  have hbb : star (C *ᵥ (T *ᵥ ξ)) ⬝ᵥ G₂ *ᵥ (C *ᵥ (T *ᵥ ξ)) = (s : ℂ) * (t : ℂ) := by
    rw [hG₁.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one hG₂ hGC hTC, hc, hreal₁ (T *ᵥ ξ)]
  have hr_nn : 0 ≤ r := (Complex.nonneg_iff.mp (hG₂.dotProduct_mulVec_nonneg ξ)).left
  have hs_nn : 0 ≤ s := (Complex.nonneg_iff.mp (hG₂.dotProduct_mulVec_nonneg (C *ᵥ v))).left
  -- Expand `0 ≤ ‖a • ξ - b • C (T ξ)‖²_{G₂} = a² r - 2 a b t + b² s t` for real `a, b`.
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * r - 2 * a * b * t + b ^ 2 * (s * t) := by
    have hξ : star ξ ⬝ᵥ G₂ *ᵥ ξ = (r : ℂ) := hreal₂ ξ
    have hq := (Complex.nonneg_iff.mp
      (hG₂.dotProduct_mulVec_nonneg ((a : ℂ) • ξ - (b : ℂ) • (C *ᵥ (T *ᵥ ξ))))).left
    simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, mulVec_sub, mulVec_smul, hξ,
      hpair, hpair', hbb, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hq
    linarith
  -- Split on `s = 0` (`a = 1, b = (r + 1)/(2t)` forces `t = 0`) vs `s > 0` (`a = s, b = 1`).
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have ht0 : t = 0 := by
      by_contra htne
      have hq := hquad 1 ((r + 1) / (2 * t))
      rw [← hs0, zero_mul, mul_zero, add_zero, one_pow, one_mul, mul_one] at hq
      have : 2 * ((r + 1) / (2 * t)) * t = r + 1 := by field_simp
      linarith
    exact ht0 ▸ mul_nonneg (hs_nn.trans hM) hr_nn
  · have hcs_re : 0 ≤ s * (s * r - t) := by have := hquad s 1; linarith
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hcs_re hs_pos)).trans
      (mul_le_mul_of_nonneg_right hM hr_nn)

end Matrix.PosSemidef
