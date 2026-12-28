/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Beta
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram.Basic
import TauCeti.Probability.Distributions.MatrixBeta.Basic
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.MatrixGamma
import TauCeti.Probability.RandomMatrices.Ginibre.Density

/-!
# Gram matrices of real and complex Ginibre matrices

Let `X` be an `m × n` matrix with independent standard Gaussian entries, real or complex, and let
`m ≤ n`. The law of the Gram matrix `X * Xᴴ` (`Matrix.rowGram X`) is a finite multiple of the
measure

`(det A) ^ a * exp (-θ tr A) d_* A`

on the cone of positive definite matrices (`TauCeti.SelfAdjointMatrix.detExpMeasure`), where `d_* A`
is the congruence-invariant measure of the cone, `a = n / 2` and `θ = 1 / 2` over `ℝ`, and `a = n`
and `θ = 1` over `ℂ`. The multiple is the one that makes the law a probability measure. For two
independent matrices `X` and `Y` with Gram matrices `A` and `B`, it follows that the ratio
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`.

## Main results

* `TauCeti.Probability.exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure` and
  `TauCeti.Probability.exists_hasLaw_rowGram_ginibreReal`: the law of a Gram matrix.
* `TauCeti.Probability.indepFun_betaRatio_rowGram_add_ginibreReal`: the ratio is independent of the
  sum.

The complex versions have `ginibreComplex` in place of `ginibreReal`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Theorem 3.2.1.
* A. M. Mathai, S. B. Provost and H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer (2022), Chapter 5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open _root_.Matrix (rowGram measurable_rowGram)
open TauCeti.SelfAdjointMatrix (betaRatio detExpMeasure
  exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure)

variable {m n p m₁ m₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The Gram law of a real Ginibre matrix, up to normalization.** For `m ≤ n` the law of `X * Xᵀ`,
where `X` is an `m × n` matrix with independent standard Gaussian entries, is a finite multiple of
`(det A) ^ (n / 2) * exp (-tr A / 2) d_* A` on the positive definite cone. -/
theorem exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure (hmn : m ≤ n) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      (ginibreReal m n).map rowGram = c • detExpMeasure ℝ m ((n : ℝ) / 2) (1 / 2) := by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h := nonsingularWishartMeasure_one_eq_smul_detExpMeasure (p := m) (ν := n) (by linarith)
  rw [← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hmn,
    ← map_wishartGram_columns_ginibreReal] at h
  exact ⟨_, ENNReal.ofReal_ne_top, by simpa only [Matrix.wishartGram_columns_eq_rowGram] using h⟩

/-- For `m ≤ n` the Gram matrix `Z * Zᵀ` of the rows of a random `m × n` matrix `Z` with independent
standard Gaussian entries has the law `(det A) ^ (n / 2) * exp (-tr A / 2) d_* A` on the positive
definite cone, up to normalization. -/
theorem exists_hasLaw_rowGram_ginibreReal {Z : Ω → Matrix (Fin m) (Fin n) ℝ} (hmn : m ≤ n)
    (hZ : HasLaw Z (ginibreReal m n) P) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      HasLaw (fun ω ↦ rowGram (Z ω)) (c • detExpMeasure ℝ m ((n : ℝ) / 2) (1 / 2)) P := by
  obtain ⟨c, hc, h⟩ := exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure hmn
  exact ⟨c, hc, HasLaw.fun_comp ⟨measurable_rowGram.aemeasurable, h⟩ hZ⟩

/-- **The ratio of real Gaussian Gram matrices is independent of their sum.** Let `A = X * Xᵀ` and
`B = Y * Yᵀ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with independent
standard Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is
independent of `A + B`. -/
theorem indepFun_betaRatio_rowGram_add_ginibreReal {X : Ω → Matrix (Fin p) (Fin m₁) ℝ}
    {Y : Ω → Matrix (Fin p) (Fin m₂) ℝ} (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      (fun ω ↦ rowGram (X ω) + rowGram (Y ω)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  exact hA.indepFun_betaRatio_add hB (hXY.comp measurable_rowGram measurable_rowGram)

/-- **The Gram law of a complex Ginibre matrix, up to normalization.** For `m ≤ n` the law of
`X * Xᴴ`, where `X` is an `m × n` matrix with independent standard complex Gaussian entries, is a
finite multiple of `(det A) ^ n * exp (-tr A) d_* A` on the positive definite cone. -/
theorem exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure (hmn : m ≤ n) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (ginibreComplex m n).map rowGram = c • detExpMeasure ℂ m n 1 := by
  obtain ⟨c, hc, h⟩ := exists_map_rowGram_withDensity_exp_eq_smul_detExpMeasure (𝕜 := ℂ)
    (κ := Fin n) (by simpa using hmn) 1
  refine ⟨ENNReal.ofReal ((Real.pi ^ (m * n))⁻¹) * c,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc, ?_⟩
  rw [ginibreComplex_eq_smul_withDensity_exp, Measure.map_smul _ measurable_rowGram.aemeasurable, h,
    smul_smul, Fintype.card_fin, Complex.finrank_real_complex, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- For `m ≤ n` the Gram matrix `Z * Zᴴ` of the rows of a random `m × n` matrix `Z` with independent
standard complex Gaussian entries has the law `(det A) ^ n * exp (-tr A) d_* A` on the positive
definite cone, up to normalization. -/
theorem exists_hasLaw_rowGram_ginibreComplex {Z : Ω → Matrix (Fin m) (Fin n) ℂ} (hmn : m ≤ n)
    (hZ : HasLaw Z (ginibreComplex m n) P) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ HasLaw (fun ω ↦ rowGram (Z ω)) (c • detExpMeasure ℂ m n 1) P := by
  obtain ⟨c, hc, h⟩ := exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure hmn
  exact ⟨c, hc, HasLaw.fun_comp ⟨measurable_rowGram.aemeasurable, h⟩ hZ⟩

/-- **The ratio of complex Gaussian Gram matrices is independent of their sum.** Let `A = X * Xᴴ`
and `B = Y * Yᴴ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with independent
standard complex Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`. -/
theorem indepFun_betaRatio_rowGram_add_ginibreComplex {X : Ω → Matrix (Fin p) (Fin m₁) ℂ}
    {Y : Ω → Matrix (Fin p) (Fin m₂) ℂ} (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      (fun ω ↦ rowGram (X ω) + rowGram (Y ω)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  exact hA.indepFun_betaRatio_add hB (hXY.comp measurable_rowGram measurable_rowGram)

end TauCeti.Probability
