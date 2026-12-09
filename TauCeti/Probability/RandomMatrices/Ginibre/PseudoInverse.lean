/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MoorePenrose
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.RandomMatrices.Ginibre.Rank
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Moments of the pseudoinverse of a real Ginibre matrix

Let `Γ` be a real Ginibre `k × l` matrix, with independent standard Gaussian entries. When
`k ≤ l`, the Gram matrix `Γ Γᵀ` is the Gram sum of the `l` columns of `Γ`, so it has the Wishart
law with `l` degrees of freedom and identity scale; in particular it is almost surely positive
definite and `Γ` has full row rank (`TauCeti.Probability.ae_posDef_mul_transpose_ginibreReal`).
Its Moore–Penrose inverse is then `Γ† = Γᵀ (Γ Γᵀ)⁻¹`, whose squared Frobenius norm is
`tr (Γ Γᵀ)⁻¹`. The inverse of `Γ Γᵀ` has the inverse-Wishart law, of
mean `(l - k - 1)⁻¹ I` when `k + 2 ≤ l`, so

`E ‖Γ†‖_F² = k / (l - k - 1)`.

Since the spectral norm is at most the Frobenius norm, Jensen's inequality then gives
`E ‖Γ†‖ ≤ √(k / (l - k - 1))`. These are the moments through which a Gaussian test matrix enters
the expected error of the randomized range finder.

The second moment is also stated as a lower Lebesgue integral in `ℝ≥0∞`.

## Main results

* `TauCeti.Probability.moorePenroseInverse_ae_eq_ginibreReal`: for `k ≤ l`, almost surely
  `Γ† = Γᵀ (Γ Γᵀ)⁻¹`.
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

/-- The inverse of the Gram sum of the columns of a matrix is measurable in the matrix. -/
private theorem measurable_symmetricInv_wishartGram_columns :
    Measurable fun X : Matrix (Fin k) (Fin l) ℝ ↦
      symmetricInv (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) :=
  measurable_symmetricInv.comp measurable_wishartGram_columns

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
  have h := (integrable_map_measure (μ := ginibreReal k l)
    (symmetricTrace k).continuous.aestronglyMeasurable
    measurable_symmetricInv_wishartGram_columns.aemeasurable).1 (by
      rw [← inverseWishartMeasure_eq_map_ginibreReal (by omega)]
      exact (symmetricTrace k).integrable_comp
        (integrable_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl)))
  simpa only [Function.comp_def, symmetricTrace_symmetricInv_wishartGram_columns] using h

/-- For `k + 2 ≤ l`, the mean of the trace of the inverse of `X Xᵀ` against the real Ginibre law
is `k / (l - k - 1)`. -/
private theorem integral_trace_inv_mul_transpose_ginibreReal (hkl : k + 2 ≤ l) :
    ∫ X, (X * Xᵀ)⁻¹.trace ∂ginibreReal k l = k / (l - k - 1) := by
  simp_rw [← symmetricTrace_symmetricInv_wishartGram_columns]
  rw [← integral_map (μ := ginibreReal k l) measurable_symmetricInv_wishartGram_columns.aemeasurable
      (symmetricTrace k).continuous.aestronglyMeasurable,
    ← inverseWishartMeasure_eq_map_ginibreReal (by omega),
    (symmetricTrace k).integral_comp_comm
      (integrable_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl)),
    integral_id_inverseWishartMeasure Matrix.PosDef.one (cast_add_one_lt hkl), map_smul,
    symmetricTrace_apply]
  simp [div_eq_inv_mul]

/-- Almost surely, the Moore–Penrose inverse of a real Ginibre matrix with `k ≤ l` is the right
inverse `Xᵀ (X Xᵀ)⁻¹`. -/
theorem moorePenroseInverse_ae_eq_ginibreReal (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ X.moorePenroseInverse) =ᵐ[ginibreReal k l]
      fun X ↦ Xᵀ * (X * Xᵀ)⁻¹ := by
  filter_upwards [ae_posDef_mul_transpose_ginibreReal hkl] with X hX
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hX ⊢
  exact Matrix.moorePenroseInverse_eq_conjTranspose_mul_inv hX.isUnit

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_moorePenroseInverse_sq_ae_eq_ginibreReal (hkl : k ≤ l) :
    (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖ ^ 2) =ᵐ[ginibreReal k l]
      fun X ↦ (X * Xᵀ)⁻¹.trace := by
  filter_upwards [ae_posDef_mul_transpose_ginibreReal hkl] with X hX
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hX ⊢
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

/-- Almost surely, the squared spectral norm of the Moore–Penrose inverse of a real Ginibre
matrix is at most its squared Frobenius norm `tr (X Xᵀ)⁻¹`. -/
private theorem l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (hkl : k ≤ l) :
    ∀ᵐ X ∂ginibreReal k l, ‖X.moorePenroseInverse‖ ^ 2 ≤ (X * Xᵀ)⁻¹.trace := by
  filter_upwards [frobenius_norm_moorePenroseInverse_sq_ae_eq_ginibreReal hkl] with X hX
  rw [← hX, Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  exact X.moorePenroseInverse.l2_opNorm_sq_le_sum_sum_norm_sq

private theorem memLp_two_l2_opNorm_moorePenroseInverse_ginibreReal (hkl : k + 2 ≤ l) :
    MemLp (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖) 2 (ginibreReal k l) := by
  have hf : AEStronglyMeasurable (fun X : Matrix (Fin k) (Fin l) ℝ ↦ ‖X.moorePenroseInverse‖)
      (ginibreReal k l) :=
    (continuous_norm.measurable.comp Matrix.measurable_moorePenroseInverse).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hf).2
    ((integrable_trace_inv_mul_transpose_ginibreReal hkl).mono' (hf.pow 2) ?_)
  filter_upwards [l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (k := k) (l := l) (by omega)]
    with X hX
  rwa [Real.norm_of_nonneg (by positivity)]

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
  have hsq : ∫ X, ‖X.moorePenroseInverse‖ ^ 2 ∂ginibreReal k l ≤ k / (l - k - 1) :=
    integral_trace_inv_mul_transpose_ginibreReal hkl ▸
      integral_mono_ae hmem.integrable_sq (integrable_trace_inv_mul_transpose_ginibreReal hkl)
        (l2_opNorm_moorePenroseInverse_sq_le_ginibreReal (by omega))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hvar.trans (by simpa using hsq)))

end L2

end TauCeti.Probability
