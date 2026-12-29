/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Perturbation
public import TauCeti.Analysis.Matrix.ConditionNumber

/-!
# Wedin's perturbation theorem for least squares

For a full-column-rank matrix `A`, relative perturbations bounded by `ε` preserve full
column rank when `κ₂(A) ε < 1`. We bound the changes of the solution and the residual
for real and complex data. The factor `κ₂(A)²` in the solution bound multiplies only
the residual term, so a consistent problem loses one power of the condition number.

* `Matrix.norm_residual_sub_le` does not require `κ₂(A) ε < 1`.
* `Matrix.norm_leastSquares_sub_le` bounds the absolute change even at the zero solution.
* `Matrix.leastSquares_perturbation` gives the relative form for nonzero solutions.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition,
  SIAM, 2002, Theorem 19.1, pp. 392–393.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private theorem solution_estimate {M μ ε X Y R : ℝ}
    (hμ : 0 < μ) (hM : 0 < M) (hκ : M / μ * ε < 1)
    (h : (1 - M / μ * ε) * μ * Y ≤ M / μ * ε * R + (ε * (M * X + R) + ε * M * X)) :
    Y ≤ M / μ * ε / (1 - M / μ * ε) * (2 * X + (M / μ + 1) * R / M) := by
  have hpos := sub_pos.mpr hκ
  apply le_of_mul_le_mul_left _ (mul_pos hpos hμ)
  refine h.trans_eq ?_
  set d := 1 - M / μ * ε
  field_simp
  ring

private theorem residual_estimate {r s e : EuclideanSpace 𝕜 m} {δ ε b : ℝ}
    (hδ : 0 ≤ δ) (hr : ‖r‖ ≤ b) (he : ‖e‖ ≤ ε * b + δ * b)
    (h : ‖r - s‖ ^ 2 ≤ (δ * ‖r‖) ^ 2 + ‖e‖ ^ 2) :
    ‖r - s‖ ≤ (ε + 2 * δ) * b := by
  calc
    _ ≤ δ * ‖r‖ + ‖e‖ := by
      exact le_of_sq_le_sq (h.trans (pow_add_pow_le (mul_nonneg hδ (norm_nonneg r))
        (norm_nonneg e) two_ne_zero)) (by positivity)
    _ ≤ _ := by linarith only [he, mul_le_mul_of_nonneg_left hr hδ]

section

variable {A D : Matrix m n 𝕜} {b f : EuclideanSpace 𝕜 m} {x y : EuclideanSpace 𝕜 n}
  {ε : ℝ}

private theorem fit_and_residual_of_condTwo
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖)
    (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y)
    (hδ : 0 ≤ A.condTwo * ε) :
    ‖(A + D).toEuclideanLin (y - x)‖ ≤
      A.condTwo * ε * ‖b - A.toEuclideanLin x‖ + ‖f - D.toEuclideanLin x‖ ∧
      ‖(b - A.toEuclideanLin x) - (b + f - (A + D).toEuclideanLin y)‖ ^ 2 ≤
        (A.condTwo * ε * ‖b - A.toEuclideanLin x‖) ^ 2 + ‖f - D.toEuclideanLin x‖ ^ 2 := by
  have hd := hx.perturbation hy hδ (by
    rw [map_add, LinearMap.add_apply, add_sub_cancel_left]
    exact norm_toEuclideanLin_le_condTwo_mul hA hD _)
  have he : (b + f - b) - ((A + D).toEuclideanLin x - A.toEuclideanLin x) =
      f - D.toEuclideanLin x := by rw [map_add, LinearMap.add_apply]; abel
  obtain ⟨hdx, hdr⟩ := hd
  rw [he] at hdx hdr
  exact ⟨hdx, hdr⟩

/-- Wedin's residual bound holds even if the original solution is zero or the perturbed
matrix loses column rank. -/
theorem norm_residual_sub_le
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) :
    ‖(b - A.toEuclideanLin x) - (b + f - (A + D).toEuclideanLin y)‖ ≤
      (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  have hδ : 0 ≤ A.condTwo * ε := by
    rw [condTwo_eq_norm_div_minimalStretch, div_mul_eq_mul_div, mul_comm ‖A‖]
    exact div_nonneg ((norm_nonneg D).trans hD) A.toEuclideanLin.minimalStretch_nonneg
  have hdr := (fit_and_residual_of_condTwo hA hD hx hy hδ).2
  have hr : ‖b - A.toEuclideanLin x‖ ≤ ‖b‖ := by
    simpa using (LinearMap.isLeastSquares_def.mp hx) 0
  have ha : ‖A.toEuclideanLin x‖ ≤ ‖b‖ := by
    rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.mp hx]
    exact A.toEuclideanLin.range.norm_starProjection_apply_le b
  rw [show (1 + 2 * A.condTwo) * ε = ε + 2 * (A.condTwo * ε) by ring]
  exact residual_estimate hδ hr ((norm_sub_le _ _).trans (add_le_add hf
    ((norm_toEuclideanLin_le_condTwo_mul hA hD x).trans
      (mul_le_mul_of_nonneg_left ha hδ)))) hdr

/-- Below the reciprocal condition number, the absolute change in the least squares
solution is bounded even when the original solution vanishes. -/
theorem norm_leastSquares_sub_le
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) :
    ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
      (2 * ‖x‖ + (A.condTwo + 1) * ‖b - A.toEuclideanLin x‖ / ‖A‖) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [show x = y from Subsingleton.elim _ _]
  have hi := A.injective_toEuclideanLin_iff.mpr (A.rank_eq_card_iff_mulVec_injective.mp hA)
  have hμ := A.toEuclideanLin.minimalStretch_pos_iff.mpr hi
  have hM := hμ.trans_le A.toEuclideanLin.minimalStretch_le_norm
  rw [norm_toContinuousLinearMap_toEuclideanLin] at hM
  have hε := nonneg_of_mul_nonneg_left ((norm_nonneg D).trans hD) hM
  have hδ := mul_nonneg A.condTwo_nonneg hε
  have hdx := (fit_and_residual_of_condTwo hA hD hx hy hδ).1
  have hop (M : Matrix m n 𝕜) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
    simpa only [Matrix.toLpLin_apply, WithLp.toLp_ofLp] using M.l2_opNorm_mulVec x.ofLp
  have hb : ‖b‖ ≤ ‖A‖ * ‖x‖ + ‖b - A.toEuclideanLin x‖ := by
    have ht := norm_le_norm_add_norm_sub' b (A.toEuclideanLin x)
    exact ht.trans (add_le_add_left (hop A) _)
  have hu := (le_norm_toEuclideanLin_add_of_norm_le hD (y - x)).trans hdx
  rw [norm_sub_rev y x, condTwo_eq_norm_div_minimalStretch] at hu
  rw [condTwo_eq_norm_div_minimalStretch] at hκ ⊢
  apply solution_estimate hμ hM hκ
  refine hu.trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add
    (hf.trans (mul_le_mul_of_nonneg_left hb hε)) ?_)))
  exact (hop D).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg x))

end

/-- **Wedin's least squares perturbation theorem.** At a nonzero least squares solution
of a problem with full column rank, relative perturbations below the reciprocal spectral
condition number preserve the rank and control both the solution and residual changes. -/
theorem leastSquares_perturbation {A D : Matrix m n 𝕜}
    {b f : EuclideanSpace 𝕜 m} {x y : EuclideanSpace 𝕜 n} {ε : ℝ}
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hκ : A.condTwo * ε < 1) (hx : A.toEuclideanLin.IsLeastSquares b x)
    (hy : (A + D).toEuclideanLin.IsLeastSquares (b + f) y) (hx₀ : x ≠ 0) :
    (A + D).rank = Fintype.card n ∧
      ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
        (2 + (A.condTwo + 1) * ‖b - A.toEuclideanLin x‖ / (‖A‖ * ‖x‖)) * ‖x‖ ∧
      ‖(b - A.toEuclideanLin x) - (b + f - (A + D).toEuclideanLin y)‖ ≤
        (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  refine ⟨rank_add_eq_card_of_condTwo_mul_lt_one hA hD hκ, ?_,
    norm_residual_sub_le hA hD hf hx hy⟩
  rw [mul_assoc _ (2 + _) ‖x‖, add_mul (2 : ℝ) _ ‖x‖, ← div_div _ ‖A‖ ‖x‖,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀)]
  exact norm_leastSquares_sub_le hA hD hf hκ hx hy

end Matrix
