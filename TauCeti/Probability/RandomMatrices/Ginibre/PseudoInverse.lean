/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MoorePenrose
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Moments of the pseudoinverse of a real Ginibre matrix

Let `Γ` be a real Ginibre `k × l` matrix, with independent standard Gaussian entries. When
`k ≤ l`, the Gram matrix `Γ Γᵀ` is the Gram sum of the `l` columns of `Γ`, so it has the Wishart
law with `l` degrees of freedom and identity scale; in particular it is almost surely positive
definite and `Γ` has full row rank. Its Moore–Penrose inverse is then `Γ† = Γᵀ (Γ Γᵀ)⁻¹`, whose
squared Frobenius norm is `tr (Γ Γᵀ)⁻¹`. The inverse of `Γ Γᵀ` has the inverse-Wishart law, of
mean `(l - k - 1)⁻¹ I` when `k + 2 ≤ l`, so

`E ‖Γ†‖_F² = k / (l - k - 1)`.

Since the spectral norm is at most the Frobenius norm, Jensen's inequality then gives
`E ‖Γ†‖ ≤ √(k / (l - k - 1))`. These are the moments through which a Gaussian test matrix enters
the expected error of the randomized range finder.

The second moment is also stated as a lower Lebesgue integral in `ℝ≥0∞`, the form that stays
meaningful at the edge of the range: for `k = 1` and `l = 2`, `‖Γ†‖_F² = 1 / ‖g‖²` for a standard
Gaussian vector `g` of the plane, whose mean is infinite.

## Main results

* `TauCeti.Probability.ae_posDef_mul_transpose_ginibreReal`: for `k ≤ l`, `Γ Γᵀ` is almost surely
  positive definite.
* `TauCeti.Probability.integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal` and
  `TauCeti.Probability.lintegral_frobenius_norm_moorePenroseInverse_sq_ginibreReal`: for
  `k + 2 ≤ l`, `E ‖Γ†‖_F² = k / (l - k - 1)`.
* `TauCeti.Probability.integral_l2_opNorm_moorePenroseInverse_ginibreReal_le`: for `k + 2 ≤ l`,
  `E ‖Γ†‖ ≤ √(k / (l - k - 1))` in the spectral norm.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, *Finding structure with randomness: probabilistic
  algorithms for constructing approximate matrix decompositions*, SIAM Review 53 (2011),
  Proposition 10.2.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), §3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {k l : ℕ}

/-- The Gram sum of the columns of `X`, as a symmetric matrix, is `X Xᵀ`. -/
private theorem coe_wishartGram_columns (X : Matrix (Fin k) (Fin l) ℝ) :
    ((wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j :
        selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) : Matrix (Fin k) (Fin k) ℝ) =
      X * Xᵀ := by
  ext i i'
  simp [Matrix.mul_apply, Matrix.transpose_apply, coe_wishartGram, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

private theorem measurable_wishartGram_columns :
    Measurable fun X : Matrix (Fin k) (Fin l) ℝ ↦ wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j :=
  measurable_wishartGram.comp (by fun_prop)

/-- The Gram sum of the columns of a real Ginibre matrix has the Wishart law of identity scale. -/
private theorem map_wishartGram_columns_ginibreReal :
    (ginibreReal k l).map (fun X ↦ wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) =
      wishartGramMeasure l (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [wishartGramMeasure_eq_map_pi, ← map_columns_ginibreReal,
    Measure.map_map measurable_wishartGram (by fun_prop)]
  rfl

/-- **A real Ginibre matrix with at least as many columns as rows has full row rank almost
surely**: `X Xᵀ` is almost surely positive definite. -/
theorem ae_posDef_mul_transpose_ginibreReal (hkl : k ≤ l) :
    ∀ᵐ X ∂ginibreReal k l, (X * Xᵀ).PosDef := by
  have h := ae_of_ae_map measurable_wishartGram_columns.aemeasurable
    (map_wishartGram_columns_ginibreReal (k := k) (l := l) ▸
      ae_posDef_wishartGramMeasure Matrix.PosDef.one hkl)
  filter_upwards [h] with X hX
  rwa [coe_wishartGram_columns] at hX

/-- The inverse of the Gram sum of the columns of a real Ginibre matrix has the inverse-Wishart
law of identity scale. -/
private theorem inverseWishartMeasure_eq_map_ginibreReal (hkl : k ≤ l) :
    inverseWishartMeasure l (1 : Matrix (Fin k) (Fin k) ℝ) =
      (ginibreReal k l).map fun X ↦
        symmetricInv (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) := by
  rw [inverseWishartMeasure_def, inv_one,
    ← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hkl,
    ← map_wishartGram_columns_ginibreReal,
    Measure.map_map measurable_symmetricInv measurable_wishartGram_columns]
  rfl

/-- The trace, as a continuous linear functional on the symmetric matrices. -/
private def symmetricTrace (k : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap (Fin k) ℝ ℝ).comp (selfAdjoint.submodule ℝ _).subtype)

private theorem symmetricTrace_apply (B : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
    symmetricTrace k B = (B : Matrix (Fin k) (Fin k) ℝ).trace :=
  rfl

private theorem symmetricTrace_symmetricInv_wishartGram_columns (X : Matrix (Fin k) (Fin l) ℝ) :
    symmetricTrace k (symmetricInv (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j)) =
      (X * Xᵀ)⁻¹.trace := by
  rw [symmetricTrace_apply, coe_symmetricInv, coe_wishartGram_columns]

private theorem cast_add_one_lt (hkl : k + 2 ≤ l) : (k : ℝ) + 1 < l := by
  exact_mod_cast (by omega : k + 1 < l)

/-- For `k + 2 ≤ l`, the trace of the inverse of `X Xᵀ` is integrable against the real Ginibre
law. -/
private theorem integrable_trace_inv_mul_transpose_ginibreReal (hkl : k + 2 ≤ l) :
    Integrable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ (X * Xᵀ)⁻¹.trace) (ginibreReal k l) := by
  have hmeas : Measurable fun X : Matrix (Fin k) (Fin l) ℝ ↦
      symmetricInv (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) :=
    measurable_symmetricInv.comp measurable_wishartGram_columns
  have h := (integrable_map_measure (μ := ginibreReal k l)
    (symmetricTrace k).continuous.aestronglyMeasurable hmeas.aemeasurable).1 (by
      rw [← inverseWishartMeasure_eq_map_ginibreReal (by omega)]
      exact (symmetricTrace k).integrable_comp
        (integrable_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl)))
  simpa only [Function.comp_def, symmetricTrace_symmetricInv_wishartGram_columns] using h

/-- For `k + 2 ≤ l`, the mean of the trace of the inverse of `X Xᵀ` against the real Ginibre law
is `k / (l - k - 1)`. -/
private theorem integral_trace_inv_mul_transpose_ginibreReal (hkl : k + 2 ≤ l) :
    ∫ X, (X * Xᵀ)⁻¹.trace ∂ginibreReal k l = k / (l - k - 1) := by
  have hmeas : Measurable fun X : Matrix (Fin k) (Fin l) ℝ ↦
      symmetricInv (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) :=
    measurable_symmetricInv.comp measurable_wishartGram_columns
  simp_rw [← symmetricTrace_symmetricInv_wishartGram_columns]
  rw [← integral_map (μ := ginibreReal k l) hmeas.aemeasurable
      (symmetricTrace k).continuous.aestronglyMeasurable,
    ← inverseWishartMeasure_eq_map_ginibreReal (by omega),
    (symmetricTrace k).integral_comp_comm
      (integrable_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl)),
    integral_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl), map_smul,
    symmetricTrace_apply]
  simp [div_eq_inv_mul]

/-- Almost surely, the Moore–Penrose inverse of a real Ginibre matrix with `k ≤ l` is the right
inverse `Xᵀ (X Xᵀ)⁻¹`. -/
private theorem moorePenroseInverse_ae_eq_ginibreReal (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ X.moorePenroseInverse) =ᵐ[ginibreReal k l]
      fun X ↦ Xᴴ * (X * Xᴴ)⁻¹ := by
  filter_upwards [ae_posDef_mul_transpose_ginibreReal hkl] with X hX
  exact Matrix.moorePenroseInverse_eq_conjTranspose_mul_inv hX.isUnit

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_moorePenroseInverse_sq_ae_eq_ginibreReal (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖ ^ 2) =ᵐ[ginibreReal k l]
      fun X ↦ (X * Xᵀ)⁻¹.trace := by
  filter_upwards [ae_posDef_mul_transpose_ginibreReal hkl] with X hX
  simpa using Matrix.frobenius_norm_moorePenroseInverse_sq hX.isUnit

/-- For `k + 2 ≤ l`, the squared Frobenius norm of the Moore–Penrose inverse of a real Ginibre
`k × l` matrix is integrable. -/
theorem integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    Integrable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖ ^ 2)
      (ginibreReal k l) :=
  (integrable_trace_inv_mul_transpose_ginibreReal hkl).congr
    (frobenius_norm_moorePenroseInverse_sq_ae_eq_ginibreReal (by omega)).symm

/-- **The second moment of the pseudoinverse of a Gaussian matrix.** For a real Ginibre `k × l`
matrix `Γ` with `k + 2 ≤ l`, `E ‖Γ†‖_F² = k / (l - k - 1)`. -/
theorem integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    ∫ X, ‖X.moorePenroseInverse‖ ^ 2 ∂ginibreReal k l = k / (l - k - 1) := by
  rw [integral_congr_ae (frobenius_norm_moorePenroseInverse_sq_ae_eq_ginibreReal (by omega)),
    integral_trace_inv_mul_transpose_ginibreReal hkl]

/-- **The second moment of the pseudoinverse of a Gaussian matrix**, as a lower Lebesgue
integral: for a real Ginibre `k × l` matrix `Γ` with `k + 2 ≤ l`, `E ‖Γ†‖_F² = k / (l - k - 1)`
in `ℝ≥0∞`. -/
theorem lintegral_frobenius_norm_moorePenroseInverse_sq_ginibreReal (hkl : k + 2 ≤ l) :
    ∫⁻ X, ENNReal.ofReal (‖X.moorePenroseInverse‖ ^ 2) ∂ginibreReal k l =
      ENNReal.ofReal (k / (l - k - 1)) := by
  rw [← integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

end Frobenius

section L2

open scoped Matrix.Norms.L2Operator

private theorem aestronglyMeasurable_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k ≤ l) :
    AEStronglyMeasurable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖)
      (ginibreReal k l) := by
  have hmeas : Measurable fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖Xᴴ * (X * Xᴴ)⁻¹‖ :=
    continuous_norm.measurable.comp (measurable_matrix_mul.comp
      (continuous_id.matrix_conjTranspose.measurable.prodMk
        (measurable_matrix_inv.comp
          (measurable_matrix_mul_conjTranspose continuous_star.measurable))))
  exact hmeas.aestronglyMeasurable.congr
    ((moorePenroseInverse_ae_eq_ginibreReal hkl).fun_comp (‖·‖)).symm

private theorem memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k + 2 ≤ l) :
    MemLp (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖) 2 (ginibreReal k l) := by
  have hF := integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq] at hF
  have hf := aestronglyMeasurable_l2_opNorm_moorePenroseInverse_ginibreReal (k := k) (l := l)
    (by omega)
  refine (memLp_two_iff_integrable_sq hf).2 (hF.mono' (hf.pow 2) ?_)
  exact Filter.Eventually.of_forall fun X ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact X.moorePenroseInverse.l2_opNorm_sq_le_sum_sum_norm_sq

/-- For `k + 2 ≤ l`, the spectral norm of the Moore–Penrose inverse of a real Ginibre `k × l`
matrix is integrable. -/
theorem integrable_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k + 2 ≤ l) :
    Integrable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖) (ginibreReal k l) :=
  (memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal hkl).integrable one_le_two

/-- **The first moment of the pseudoinverse of a Gaussian matrix.** For a real Ginibre `k × l`
matrix `Γ` with `k + 2 ≤ l`, `E ‖Γ†‖ ≤ √(k / (l - k - 1))` in the spectral norm. -/
theorem integral_l2_opNorm_moorePenroseInverse_ginibreReal_le (hkl : k + 2 ≤ l) :
    ∫ X, ‖X.moorePenroseInverse‖ ∂ginibreReal k l ≤ √(k / (l - k - 1)) := by
  have hmem := memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal hkl
  have hvar := variance_nonneg (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖)
    (ginibreReal k l)
  rw [variance_eq_sub hmem, sub_nonneg] at hvar
  have hF := integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl
  have hFint := integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal hkl
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq] at hF hFint
  have hsq : ∫ X, ‖X.moorePenroseInverse‖ ^ 2 ∂ginibreReal k l ≤ k / (l - k - 1) :=
    hFint ▸ integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hF
      (Filter.Eventually.of_forall fun X ↦ X.moorePenroseInverse.l2_opNorm_sq_le_sum_sum_norm_sq)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hvar.trans (by simpa using hsq)))

end L2

end TauCeti.Probability
