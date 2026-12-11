/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Weighted extremizers of skew-adjoint forms

The absolute value of a skew-adjoint quadratic form, normalized by a positive diagonal
weight, is maximized at a solution of a weighted eigenvector equation. This is the
spectral reduction used in Montgomery and Vaughan, *Hilbert's inequality*, §3.
-/

public section

open Complex
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-- A skew-adjoint matrix on a nonempty finite index type has a weighted unit vector that
maximizes the norm of its quadratic form on the weighted unit sphere. Its weighted eigenvalue
is `I * t`, and `|t|` bounds the ratio of the form to the weighted squared norm at any vector. -/
theorem exists_weighted_mulVec_extremizer_of_conjTranspose_eq_neg
    {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n ℂ) (hA : Aᴴ = -A)
    {δ : n → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ (t : ℝ) (v : n → ℂ), (∑ i, ‖v i‖ ^ 2 / δ i) = 1 ∧
      (∀ i, (A *ᵥ v) i = I * (↑(t / δ i) : ℂ) * v i) ∧
      ∀ u : n → ℂ, ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ |t| * ∑ i, ‖u i‖ ^ 2 / δ i := by
  classical
  let d : n → ℂ := fun i ↦ (Real.sqrt (δ i) : ℂ)
  let D := diagonal d
  let B := (-I) • (D * A * D)
  have hd (i : n) : d i ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ i)).ne'
  have hD : Dᴴ = D := by simp [D, d, diagonal_conjTranspose]
  have hB : B.IsHermitian := by
    simp [IsHermitian, B, conjTranspose_smul, hD, hA, mul_assoc]
  have hDrow (x : n → ℂ) (i : n) : (D *ᵥ x) i = d i * x i := mulVec_diagonal d x i
  have hweight (x : n → ℂ) (i : n) : ‖(D *ᵥ x) i‖ ^ 2 / δ i = ‖x i‖ ^ 2 := by
    simp only [hDrow, norm_mul, mul_pow, d, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hδ i).le]
    rw [mul_comm, mul_div_cancel_right₀ _ (hδ i).ne']
  obtain ⟨j, hj⟩ := Pi.exists_norm_apply_eq_norm hB.eigenvalues
  let t := hB.eigenvalues j
  let x := hB.eigenvectorBasis j
  let v := D *ᵥ WithLp.ofLp x
  have ht : ‖B‖ = |t| := hB.l2_opNorm_eq_norm_eigenvalues.trans hj.symm
  refine ⟨t, v, ?_, ?_, ?_⟩
  · simp only [v, hweight, ← EuclideanSpace.norm_sq_eq x, x, hB.eigenvectorBasis.norm_eq_one,
      one_pow]
  · intro i
    have he : -I * (d i * (A *ᵥ v) i) = (t : ℂ) * (WithLp.ofLp x) i := by
      simpa only [B, smul_mulVec, ← mulVec_mulVec, hDrow, v, t, x, Pi.smul_apply,
        smul_eq_mul, real_smul] using congrFun (hB.mulVec_eigenvectorBasis j) i
    have hd2 : d i ^ 2 = (δ i : ℂ) := by
      simp only [d, ← ofReal_pow, Real.sq_sqrt (hδ i).le]
    have hv : v i = d i * WithLp.ofLp x i := hDrow _ _
    rw [ofReal_div, ← hd2, hv]
    field_simp [hd i]
    linear_combination I * he + d i * (A *ᵥ v) i * I_sq
  · intro u
    let y : n → ℂ := fun i ↦ u i / d i
    have hy : D *ᵥ y = u := funext fun i ↦
      (hDrow y i).trans ((mul_comm _ _).trans (div_mul_cancel₀ _ (hd i)))
    have hstar : star y ᵥ* D = star u := by rw [← hD, ← star_mulVec, hy]
    have hform : star y ⬝ᵥ (B *ᵥ y) = -I * (star u ⬝ᵥ (A *ᵥ u)) := by
      simp only [B, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
        dotProduct_mulVec (star y) D, hstar, hy]
    have hnorm := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y) (WithLp.toLp 2 (B *ᵥ y))
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      dotProduct_comm (B *ᵥ y), hform, norm_mul, norm_neg, norm_I, one_mul] at hnorm
    have hop := B.l2_opNorm_mulVec (WithLp.toLp 2 y)
    rw [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp] at hop
    calc
      _ ≤ ‖WithLp.toLp 2 y‖ * (‖B‖ * ‖WithLp.toLp 2 y‖) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
      _ = |t| * ∑ i, ‖u i‖ ^ 2 / δ i := by
        simp only [← hy, ht, hweight, ← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y)]
        ring

end Matrix
