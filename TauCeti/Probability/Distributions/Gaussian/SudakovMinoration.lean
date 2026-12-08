/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Order.GroupWithZero.Finset
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique

/-!
# Sudakov's minoration

If the coordinates of a centred Gaussian vector in `ℝⁿ` are pairwise at `L²` distance at least
`ε`, its expected maximum is at least `c ε √(log n)` for an absolute constant `c > 0`
(`Matrix.PosSemidef.sudakov_minoration`, with `c = 1 / 156`). This is a lower counterpart of
the `√(2 log n)` upper bound for maxima of `n` sub-Gaussian variables.

The proof compares the vector with `N(0, (ε² / 2) I)`, whose increments are exactly `ε²`, by the
Sudakov–Fernique inequality (`Matrix.PosSemidef.sudakov_fernique`). This reduces the statement to
the lower bound `√(log n) / 110` on the expected maximum of `n` independent standard Gaussians
(`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`).

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.4.1 (Sudakov's minoration inequality).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sudakov's minoration** (Vershynin, Theorem 7.4.1). If the increments
`S i i + S j j - 2 * S i j` of a centred Gaussian vector with positive semidefinite covariance
`S`, indexed by a nonempty finite type of cardinality `n`, are at least `ε ^ 2` for all `i ≠ j`,
then its expected maximum is at least `ε √(log n) / 156`. -/
theorem Matrix.PosSemidef.sudakov_minoration [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (h : ∀ i j, i ≠ j → ε ^ 2 ≤ S i i + S j j - 2 * S i j) :
    ε * √(Real.log (Fintype.card ι)) / 156 ≤
      ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S := by
  set σ : ℝ := |ε| / √2 with hσ_def
  have hσ : 0 ≤ σ := by positivity
  have hσ2 : σ ^ 2 = ε ^ 2 / 2 := by
    rw [hσ_def, div_pow, sq_abs, sq_sqrt zero_le_two]
  -- Compare with `N(0, σ² I)`, whose increments are `2 σ² = ε²` off the diagonal.
  have hcomp := hS.sudakov_fernique (S := σ ^ 2 • (1 : Matrix ι ι ℝ)) fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp
      linarith
    · simp [Matrix.one_apply_ne hij, hσ2]
      linarith [h i j hij]
  rw [EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))] at hcomp
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, ← mul₀_sup' hσ, integral_const_mul] at hcomp
  have hL : 0 ≤ √(Real.log (Fintype.card ι)) := sqrt_nonneg _
  have hsqrt2 : √2 ≤ 709 / 500 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  -- Since `110 √2 ≤ 110 * 709 / 500 < 156`, we have `ε / 156 ≤ |ε| / (110 √2) = σ / 110`.
  have hεσ : ε / 156 ≤ σ / 110 := by
    rw [hσ_def, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [mul_nonneg (sub_nonneg.2 (le_abs_self ε)) (sqrt_nonneg 2),
      mul_nonneg (abs_nonneg ε) (sub_nonneg.2 hsqrt2), abs_nonneg ε]
  calc ε * √(Real.log (Fintype.card ι)) / 156
        = ε / 156 * √(Real.log (Fintype.card ι)) := by ring
    _ ≤ σ / 110 * √(Real.log (Fintype.card ι)) := mul_le_mul_of_nonneg_right hεσ hL
    _ = σ * (√(Real.log (Fintype.card ι)) / 110) := by ring
    _ ≤ σ * ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) :=
        mul_le_mul_of_nonneg_left sqrt_log_card_div_le_integral_sup'_stdGaussian hσ
    _ ≤ _ := hcomp
