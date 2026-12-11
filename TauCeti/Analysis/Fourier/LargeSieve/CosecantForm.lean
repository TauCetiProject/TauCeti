/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.WeightedSkewAdjoint

/-!
# Spectral reduction for the weighted cosecant inequality

To bound the quadratic cosecant sum by a weighted coefficient norm, it suffices to
control the squared row norms at normalized solutions of the weighted imaginary
eigenvector equations. This is the extremal-vector step in Montgomery and Vaughan,
*Hilbert's inequality*, J. London Math. Soc. (2) **8** (1974), 73–82, §3.
-/

public section

open Complex Matrix

namespace TauCeti

/-- A bound for the weighted squared row sums on normalized, weighted imaginary eigenvectors
bounds the cosecant form on all vectors. The diagonal is zero by totalized division. No
separation assumption is needed for this reduction; one is used to prove the row bound. -/
theorem norm_sum_div_sin_le_of_weighted_row_bound {ι : Type*} [Fintype ι]
    {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {B : ℝ}
    (hrow : ∀ (t : ℝ) (v : ι → ℂ), (∑ i, ‖v i‖ ^ 2 / δ i) = 1 →
      (∀ i, ∑ j, ((Real.sin (x i - x j))⁻¹ : ℝ) * v j = I * (↑(t / δ i) : ℂ) * v i) →
      ∑ i, δ i * ‖∑ j, ((Real.sin (x i - x j))⁻¹ : ℝ) * v j‖ ^ 2 ≤ B) (u : ι → ℂ) :
    ‖∑ i, ∑ j, u i * star (u j) / (Real.sin (x i - x j) : ℂ)‖ ≤
      Real.sqrt B * ∑ i, ‖u i‖ ^ 2 / δ i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  let A : Matrix ι ι ℂ := Matrix.of fun i j ↦ ((Real.sin (x i - x j))⁻¹ : ℝ)
  have hA : Aᴴ = -A := by
    ext i j
    rw [conjTranspose_apply, Matrix.neg_apply]
    simp only [A, of_apply, star_def, ← neg_sub (x i) (x j), Real.sin_neg,
      inv_neg, map_neg, ofReal_neg, conj_ofReal]
  obtain ⟨t, v, hv, heig, hbound⟩ :=
    A.exists_weighted_mulVec_extremizer_of_conjTranspose_eq_neg hA hδ
  have ht2 : t ^ 2 ≤ B := by
    have hrow' : ∑ i, δ i * ‖(A *ᵥ v) i‖ ^ 2 ≤ B := by
      simp only [A, mulVec, dotProduct, of_apply] at heig ⊢
      exact hrow t v hv heig
    calc
      t ^ 2 = t ^ 2 * ∑ i, ‖v i‖ ^ 2 / δ i := by rw [hv, mul_one]
      _ = ∑ i, δ i * ‖(A *ᵥ v) i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [heig, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [(hδ i).ne']
      _ ≤ B := hrow'
  have ht := Real.sqrt_le_sqrt ht2
  rw [Real.sqrt_sq_eq_abs] at ht
  calc
    _ = ‖star (star u) ⬝ᵥ (A *ᵥ star u)‖ := by
      rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
      simp only [Pi.star_apply, star_star, A, of_apply, ofReal_inv, div_eq_mul_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ ≤ |t| * ∑ i, ‖(star u) i‖ ^ 2 / δ i := hbound (star u)
    _ ≤ Real.sqrt B * ∑ i, ‖u i‖ ^ 2 / δ i := by
      simpa only [Pi.star_apply, norm_star] using
        mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun i _ ↦
          div_nonneg (sq_nonneg _) (hδ i).le : 0 ≤ ∑ i, ‖star u i‖ ^ 2 / δ i)

end TauCeti
