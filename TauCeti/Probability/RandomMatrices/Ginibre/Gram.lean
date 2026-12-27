/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Probability.RandomMatrices.Ginibre.Density

/-!
# Gram matrices of real and complex Ginibre matrices

Let `X` be an `m × n` matrix with independent standard Gaussian entries, real or complex, and let
`m ≤ n`. The law of the Gram matrix `X * Xᴴ` (`Matrix.rowGram X`) is a finite
multiple of the measure

`(det A) ^ a * exp (-θ tr A) d_* A`

on the cone of positive definite matrices (`TauCeti.SelfAdjointMatrix.detExpMeasure`), where `d_* A`
is the congruence-invariant measure of the cone, `a = n / 2` and `θ = 1 / 2` over `ℝ`, and `a = n`
and `θ = 1` over `ℂ`. The multiple is the one that makes the law a probability measure.

## Main results

* `TauCeti.Probability.ginibreReal_eq_smul_withDensity_exp` and
  `TauCeti.Probability.ginibreComplex_eq_smul_withDensity_exp`: the two Ginibre laws have a density
  proportional to `exp (-θ tr (X * Xᴴ))`.
* `TauCeti.Probability.exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure` and
  `TauCeti.Probability.exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure`: the Gram laws.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Theorem 3.2.1.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer (2022), Chapter 5.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal Matrix TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open _root_.Matrix (rowGram measurable_rowGram)
open TauCeti.SelfAdjointMatrix (detExpMeasure
  exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure)

variable {m n : ℕ}

/-- The real Ginibre law has the density `(2 π) ^ (-(m n) / 2) * exp (-tr (X * Xᴴ) / 2)`. -/
theorem ginibreReal_eq_smul_withDensity_exp (m n : ℕ) :
    ginibreReal m n = ENNReal.ofReal ((2 * Real.pi) ^ (-((m : ℝ) * n) / 2)) •
      volume.withDensity fun X : Matrix (Fin m) (Fin n) ℝ ↦
        ENNReal.ofReal (Real.exp (-(1 / 2 * RCLike.re (X * Xᴴ).trace))) := by
  rw [ginibreReal_def, matrixNormalMeasure_eq_withDensity _ Matrix.PosDef.one Matrix.PosDef.one,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun X ↦ ?_)
  rw [matrixNormalPDF_eq_ofReal]
  dsimp only
  rw [matrixNormalPDFReal_of_posDef _ _ Matrix.PosDef.one Matrix.PosDef.one, Pi.smul_apply,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.one_mul,
    Matrix.mul_one, sub_zero, Matrix.trace_mul_comm Xᵀ X, RCLike.re_to_real,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ring_nf

/-- The complex Ginibre law has the density `π ^ (-(m n)) * exp (-tr (X * Xᴴ))`. -/
theorem ginibreComplex_eq_smul_withDensity_exp (m n : ℕ) :
    ginibreComplex m n = ENNReal.ofReal ((Real.pi ^ (m * n))⁻¹) •
      volume.withDensity fun X : Matrix (Fin m) (Fin n) ℂ ↦
        ENNReal.ofReal (Real.exp (-(1 * RCLike.re (X * Xᴴ).trace))) := by
  rw [ginibreComplex_eq_withDensity, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun X ↦ ?_)
  rw [ginibreComplexPDF_eq_exp_neg_trace, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), one_mul, div_eq_inv_mul, RCLike.re_eq_complex_re]

/-- **The Gram law of a real Ginibre matrix, up to normalization.** For `m ≤ n` the law of `X * Xᵀ`,
where `X` is an `m × n` matrix with independent standard Gaussian entries, is a finite multiple of
`(det A) ^ (n / 2) * exp (-tr A / 2) d_* A` on the positive definite cone. -/
theorem exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure (hmn : m ≤ n) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      (ginibreReal m n).map rowGram = c • detExpMeasure ℝ m ((n : ℝ) / 2) (1 / 2) := by
  obtain ⟨c, hc, h⟩ := exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure (𝕜 := ℝ) hmn (1 / 2)
  refine ⟨ENNReal.ofReal ((2 * Real.pi) ^ (-((m : ℝ) * n) / 2)) * c,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc, ?_⟩
  rw [ginibreReal_eq_smul_withDensity_exp, Measure.map_smul _ measurable_rowGram.aemeasurable, h,
    smul_smul, finrank_self, Nat.cast_one, one_mul]

/-- **The Gram law of a complex Ginibre matrix, up to normalization.** For `m ≤ n` the law of
`X * Xᴴ`, where `X` is an `m × n` matrix with independent standard complex Gaussian entries, is a
finite multiple of `(det A) ^ n * exp (-tr A) d_* A` on the positive definite cone. -/
theorem exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure (hmn : m ≤ n) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (ginibreComplex m n).map rowGram = c • detExpMeasure ℂ m n 1 := by
  obtain ⟨c, hc, h⟩ := exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure (𝕜 := ℂ) hmn 1
  refine ⟨ENNReal.ofReal ((Real.pi ^ (m * n))⁻¹) * c,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc, ?_⟩
  rw [ginibreComplex_eq_smul_withDensity_exp, Measure.map_smul _ measurable_rowGram.aemeasurable, h,
    smul_smul, Complex.finrank_real_complex, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

end TauCeti.Probability
