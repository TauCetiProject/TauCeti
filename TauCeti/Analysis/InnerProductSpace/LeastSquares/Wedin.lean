/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Perturbation
public import TauCeti.Analysis.Matrix.ConditionNumber
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Wedin's perturbation theorem for least squares

For a full-column-rank matrix `A`, relative perturbations bounded by `ε` preserve full
column rank when `κ₂(A) ε < 1`. We bound the changes of the solution and the residual
for real and complex data. The factor `κ₂(A)²` in the solution bound multiplies only
the residual term, so a consistent problem loses one power of the condition number.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition,
  SIAM, 2002, Theorem 19.1, pp. 392–393.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Spectral condition number of a rectangular matrix: the largest singular value divided
by the smallest of the singular values indexed by the columns. The quotient is zero when
the columns are dependent. -/
noncomputable def condTwo (A : Matrix m n 𝕜) : ℝ :=
  A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (Fintype.card n - 1)

/-- The spectral condition number as a ratio of singular values. -/
theorem condTwo_def (A : Matrix m n 𝕜) :
    A.condTwo = A.toEuclideanLin.singularValues 0 /
      A.toEuclideanLin.singularValues (Fintype.card n - 1) := (rfl)

/-- The spectral condition number is the ratio of the greatest to the least stretch. -/
theorem condTwo_eq_norm_div_minimalStretch (A : Matrix m n 𝕜) :
    A.condTwo = ‖A‖ / A.toEuclideanLin.minimalStretch := by
  rw [condTwo_def, l2_opNorm_eq_singularValues_zero, LinearMap.minimalStretch_def,
    finrank_euclideanSpace]

/-- On square matrices the singular-value ratio gives the usual spectral condition number. -/
theorem condTwo_eq_conditionNumber (A : Matrix n n 𝕜) :
    A.condTwo = TauCeti.conditionNumber A := by
  rw [condTwo_def, conditionNumber_eq_singularValues_div]

private theorem norm_apply_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← norm_toContinuousLinearMap_toEuclideanLin]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm x

private theorem perturbation_le {A D : Matrix m n 𝕜} {ε : ℝ}
    (hμ : 0 < A.toEuclideanLin.minimalStretch) (hD : ‖D‖ ≤ ε * ‖A‖)
    (z : EuclideanSpace 𝕜 n) :
    ‖D.toEuclideanLin z‖ ≤ A.condTwo * ε * ‖A.toEuclideanLin z‖ := by
  calc
    _ ≤ ‖D‖ * ‖z‖ := norm_apply_le D z
    _ = ‖D‖ / A.toEuclideanLin.minimalStretch *
        (A.toEuclideanLin.minimalStretch * ‖z‖) := by field_simp
    _ ≤ (ε * ‖A‖) / A.toEuclideanLin.minimalStretch * ‖A.toEuclideanLin z‖ := by
      apply mul_le_mul (div_le_div_of_nonneg_right hD hμ.le)
        (A.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply z) (by positivity)
      exact div_nonneg ((norm_nonneg _).trans hD) hμ.le
    _ = _ := by rw [condTwo_eq_norm_div_minimalStretch]; ring

private theorem lower_perturbed {A D : Matrix m n 𝕜} {ε : ℝ}
    (hμ : 0 < A.toEuclideanLin.minimalStretch) (hD : ‖D‖ ≤ ε * ‖A‖)
    (hκ : A.condTwo * ε < 1) (z : EuclideanSpace 𝕜 n) :
    (1 - A.condTwo * ε) * A.toEuclideanLin.minimalStretch * ‖z‖ ≤
      ‖(A + D).toEuclideanLin z‖ := by
  rw [mul_assoc, map_add, LinearMap.add_apply]
  refine (mul_le_mul_of_nonneg_left (A.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply z)
    (sub_nonneg.mpr hκ.le)).trans ?_
  have he := norm_sub_norm_le (A.toEuclideanLin z) (-D.toEuclideanLin z)
  rw [norm_neg, sub_neg_eq_add] at he
  linarith only [perturbation_le hμ hD z, he]

/-- A perturbation within the reciprocal condition number preserves full column rank. -/
theorem rank_add_eq_card_of_condTwo_mul_lt_one {A D : Matrix m n 𝕜} {ε : ℝ}
    (hA : A.rank = Fintype.card n) (hD : ‖D‖ ≤ ε * ‖A‖) (hκ : A.condTwo * ε < 1) :
    (A + D).rank = Fintype.card n := by
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA ⊢
  by_cases h : Nontrivial (EuclideanSpace 𝕜 n)
  · have hμ := A.toEuclideanLin.minimalStretch_pos_iff.mpr hA
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hne
    have hu := lower_perturbed hμ hD hκ z
    rw [hz, norm_zero] at hu
    exact hu.not_gt (mul_pos (mul_pos (sub_pos.mpr hκ) hμ) (norm_pos_iff.mpr hne))
  · let := not_nontrivial_iff_subsingleton.mp h
    exact Function.injective_of_subsingleton _

private theorem solution_estimate {M μ ε X Y R : ℝ}
    (hμ : 0 < μ) (hM : 0 < M) (hX : 0 < X) (hκ : M / μ * ε < 1)
    (h : (1 - M / μ * ε) * μ * Y ≤ M / μ * ε * R + (ε * (M * X + R) + ε * M * X)) :
    Y ≤ M / μ * ε / (1 - M / μ * ε) * (2 + (M / μ + 1) * R / (M * X)) * X := by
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
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
      linarith only [h, mul_nonneg (mul_nonneg hδ (norm_nonneg r)) (norm_nonneg e)]
    _ ≤ _ := by linarith only [he, mul_le_mul_of_nonneg_left hr hδ]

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
  refine ⟨rank_add_eq_card_of_condTwo_mul_lt_one hA hD hκ, ?_⟩
  let : Nontrivial (EuclideanSpace 𝕜 n) := ⟨x, 0, hx₀⟩
  rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff] at hA
  have hμ := A.toEuclideanLin.minimalStretch_pos_iff.mpr hA
  have hM := hμ.trans_le A.toEuclideanLin.minimalStretch_le_norm
  rw [norm_toContinuousLinearMap_toEuclideanLin] at hM
  have hε := nonneg_of_mul_nonneg_left ((norm_nonneg D).trans hD) hM
  have hδ : 0 ≤ A.condTwo * ε := by rw [condTwo_eq_norm_div_minimalStretch]; positivity
  have hd := hx.perturbation hy hδ hκ.le (by
    rw [map_add, LinearMap.add_apply, add_sub_cancel_left]
    exact perturbation_le hμ hD _)
  have he : (b + f - b) - ((A + D).toEuclideanLin x - A.toEuclideanLin x) =
      f - D.toEuclideanLin x := by rw [map_add, LinearMap.add_apply]; abel
  obtain ⟨hdx, hdr⟩ := hd
  rw [he] at hdx hdr
  constructor
  · have hb : ‖b‖ ≤ ‖A‖ * ‖x‖ + ‖b - A.toEuclideanLin x‖ := by
      have ht := norm_add_le (A.toEuclideanLin x) (b - A.toEuclideanLin x)
      rw [show A.toEuclideanLin x + (b - A.toEuclideanLin x) = b by abel] at ht
      exact ht.trans (add_le_add_left (norm_apply_le A x) _)
    have hu := (lower_perturbed hμ hD hκ (y - x)).trans hdx
    rw [norm_sub_rev y x, condTwo_eq_norm_div_minimalStretch] at hu
    rw [condTwo_eq_norm_div_minimalStretch] at hκ ⊢
    apply solution_estimate hμ hM (norm_pos_iff.mpr hx₀) hκ
    refine hu.trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add
      (hf.trans (mul_le_mul_of_nonneg_left hb hε)) ?_)))
    exact (norm_apply_le D x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg x))
  · have hr : ‖b - A.toEuclideanLin x‖ ≤ ‖b‖ := by
      simpa using (LinearMap.isLeastSquares_def.mp hx) 0
    have ha : ‖A.toEuclideanLin x‖ ≤ ‖b‖ := by
      rw [LinearMap.isLeastSquares_iff_apply_eq_starProjection.mp hx]
      exact A.toEuclideanLin.range.norm_starProjection_apply_le b
    rw [show (1 + 2 * A.condTwo) * ε = ε + 2 * (A.condTwo * ε) by ring]
    exact residual_estimate hδ hr ((norm_sub_le _ _).trans (add_le_add hf
      ((perturbation_le hμ hD x).trans (mul_le_mul_of_nonneg_left ha hδ)))) hdr

end Matrix
