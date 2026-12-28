/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosDef.Ratio
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Jacobi.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Jacobi.Eigenvalues
import TauCeti.Probability.RandomMatrices.Ginibre.Gram

/-!
# The Jacobi ensemble as the eigenvalue law of a ratio of Gaussian Gram matrices

Let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent standard Gaussian
entries, real or complex, with `p ≤ m₁` and `p ≤ m₂`, and let `A = X * Xᴴ` and `B = Y * Yᴴ`. This
file proves that the eigenvalues of the ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` form a
Jacobi ensemble on `(0, 1)`. In the real case `β = 1` and the parameters are `(m₁ - p - 1) / 2` and
`(m₂ - p - 1) / 2`; in the complex case `β = 2` and the parameters are `m₁ - p` and `m₂ - p`. The
density of the ordered eigenvalues is normalized by Gamma functions in the real case and by
factorials in the complex case. Moreover the ratio has the law of the diagonal matrix of its
decreasing eigenvalues conjugated by an independent orthogonal or unitary matrix with Haar law.

The Gram matrices have matrix Gamma laws with the same rate, so these are cases of the results over
both fields in `TauCeti.Probability.RandomMatrices.BetaEnsemble.Jacobi.Eigenvalues`.

## Main results

* `TauCeti.Probability.hasLaw_betaRatio_rowGram_ginibreReal`: the law of the ratio.
* `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal` and
  `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_withDensity`: the law
  of its ordered eigenvalues and their density.
* `TauCeti.Probability.hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal`: symmetric
  statistics.
* `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_one`: for `p = 1` the
  ratio has the law `Beta(m₁ / 2, m₂ / 2)`.

The complex versions have `ginibreComplex` in place of `ginibreReal`; for `p = 1` the law is
`Beta(m₁, m₂)`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), Chapter 3.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.3.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module ProbabilityTheory Real Set selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

section Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m₁ m₂ : ℕ}
  {X : Ω → Matrix (Fin p) (Fin m₁) ℝ} {Y : Ω → Matrix (Fin p) (Fin m₂) ℝ}

/-- The Jacobi parameter of a real Gram matrix with `m` columns. -/
private theorem div_two_sub_dimDivRank_real (m p : ℕ) :
    (m : ℝ) / 2 - dimDivRank ℝ p = (m - p - 1) / 2 := by
  rw [dimDivRank_real]
  ring

/-- For `p ≤ m` the shape `m / 2` of a real Gram matrix is in the range of the Jacobi ensemble. -/
private theorem dimDivRank_real_sub_one_lt {m : ℕ} (h : p ≤ m) :
    dimDivRank ℝ p - 1 < (m : ℝ) / 2 := by
  have h' : (p : ℝ) ≤ m := by exact_mod_cast h
  rw [dimDivRank_real]
  linarith

/-- **Eigenvalues and eigenvectors of the ratio of real Gaussian Gram matrices.** Let `A = X * Xᵀ`
and `B = Y * Yᵀ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with independent
standard Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has
the law of `V diag(λ) Vᵀ`, where the decreasing vector `λ` has as its law `p!` times the Jacobi
ensemble at `β = 1` with parameters `(m₁ - p - 1) / 2` and `(m₂ - p - 1) / 2` on the strictly
decreasing chamber, and the orthogonal frame `V` is independent of `λ` with Haar probability law. -/
theorem hasLaw_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      ((((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).restrict
        {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin p) ℝ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  have h := hasLaw_betaRatio_map_prod_haarProb (dimDivRank_real_sub_one_lt h₁)
    (dimDivRank_real_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [finrank_self, Nat.cast_one, div_two_sub_dimDivRank_real, div_two_sub_dimDivRank_real] at h

/-- **The Jacobi ensemble at `β = 1` as an eigenvalue law.** Let `A = X * Xᵀ` and `B = Y * Yᵀ`,
where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with independent standard Gaussian
entries, `p ≤ m₁` and `p ≤ m₂`. Then the decreasing eigenvalue vector of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has as its law `p!` times the Jacobi ensemble at `β = 1`
with parameters `(m₁ - p - 1) / 2` and `(m₂ - p - 1) / 2` on the strictly decreasing chamber. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      ((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).restrict
        {x | StrictAnti x}) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  have h := hasLaw_orderedEigenvalues_betaRatio (dimDivRank_real_sub_one_lt h₁)
    (dimDivRank_real_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [finrank_self, Nat.cast_one, div_two_sub_dimDivRank_real, div_two_sub_dimDivRank_real] at h

/-- **The eigenvalue density of the ratio of real Gaussian Gram matrices**, with its normalization.
Let `A = X * Xᵀ` and `B = Y * Yᵀ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices
with independent standard Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then the decreasing eigenvalue
vector of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the density
`p! Z⁻¹ ∏ᵢ xᵢ ^ ((m₁ - p - 1) / 2) (1 - xᵢ) ^ ((m₂ - p - 1) / 2) ∏_{i<j} |xᵢ - xⱼ|` on the strictly
decreasing tuples with entries in `(0, 1)` and zero elsewhere, where
`Z = ∏_{j<p} Γ((m₁ - j) / 2) Γ((m₂ - j) / 2) Γ(1 + (j + 1) / 2) / (Γ((m₁ + m₂ - j) / 2) Γ(3 / 2))`.
-/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_withDensity (h₁ : p ≤ m₁)
    (h₂ : p ≤ m₂) (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      (volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}.indicator
        fun x ↦ ENNReal.ofReal (p ! / (∏ j ∈ Finset.range p, Real.Gamma ((m₁ - j) / 2) *
          Real.Gamma ((m₂ - j) / 2) * Real.Gamma (1 + (j + 1) / 2) /
            (Real.Gamma ((m₁ + m₂ - j) / 2) * Real.Gamma (3 / 2))) *
          (∏ i, x i ^ (((m₁ : ℝ) - p - 1) / 2) * (1 - x i) ^ (((m₂ : ℝ) - p - 1) / 2)) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j|))) P := by
  have h₁' : (p : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (p : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY
  rw [smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity,
    jacobiBetaPartition_beta_one_eq_prod_Gamma (by linarith) (by linarith)] at h
  simpa only [rpow_one] using h

/-- **Symmetric statistics of the eigenvalues of the ratio of real Gaussian Gram matrices.** Let
`A = X * Xᵀ` and `B = Y * Yᵀ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with
independent standard Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. A statistic of the eigenvalues of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` that does not depend on their order has the law of the
same statistic of the Jacobi ensemble at `β = 1` with parameters `(m₁ - p - 1) / 2` and
`(m₂ - p - 1) / 2`. -/
theorem hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) {E : Type*} [MeasurableSpace E] {F : (Fin p → ℝ) → E}
    (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    HasLaw (fun ω ↦ F (orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω)))))
      ((jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).map F) P :=
  HasLaw.fun_comp
    ⟨hF.aemeasurable, map_smul_restrict_setOf_strictAnti_jacobiBetaEnsemble _ _ _ hF hFσ⟩
    (hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY)

/-- **The one-dimensional ratio is a Beta variable.** Let `m₁, m₂ ≥ 1` and let `X` and `Y` be
independent `1 × m₁` and `1 × m₂` matrices with independent standard Gaussian entries. Then the
single eigenvalue of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`, where `A = X * Xᵀ` and `B = Y * Yᵀ`,
has the law `Beta(m₁ / 2, m₂ / 2)`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_one
    {X : Ω → Matrix (Fin 1) (Fin m₁) ℝ} {Y : Ω → Matrix (Fin 1) (Fin m₂) ℝ} (h₁ : 1 ≤ m₁)
    (h₂ : 1 ≤ m₂) (hX : HasLaw X (ginibreReal 1 m₁) P) (hY : HasLaw Y (ginibreReal 1 m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))) 0)
      (betaMeasure (m₁ / 2) (m₂ / 2)) P := by
  have h₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (1 : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY
    (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  rwa [jacobiBetaEnsemble_one_map_eval_zero _ (by rw [Nat.cast_one]; linarith)
    (by rw [Nat.cast_one]; linarith), Nat.cast_one,
    show ((m₁ : ℝ) - 1 - 1) / 2 + 1 = m₁ / 2 by ring,
    show ((m₂ : ℝ) - 1 - 1) / 2 + 1 = m₂ / 2 by ring] at h

end Real

section Complex

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m₁ m₂ : ℕ}
  {X : Ω → Matrix (Fin p) (Fin m₁) ℂ} {Y : Ω → Matrix (Fin p) (Fin m₂) ℂ}

/-- For `p ≤ m` the shape `m` of a complex Gram matrix is in the range of the Jacobi ensemble. -/
private theorem dimDivRank_complex_sub_one_lt {m : ℕ} (h : p ≤ m) :
    dimDivRank ℂ p - 1 < (m : ℝ) := by
  have h' : (p : ℝ) ≤ m := by exact_mod_cast h
  rw [dimDivRank_complex]
  linarith

/-- **Eigenvalues and eigenvectors of the ratio of complex Gaussian Gram matrices.** Let
`A = X * Xᴴ` and `B = Y * Yᴴ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with
independent standard complex Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the law of `V diag(λ) Vᴴ`, where the decreasing vector
`λ` has as its law `p!` times the Jacobi ensemble at `β = 2` with parameters `m₁ - p` and `m₂ - p`
on the strictly decreasing chamber, and the unitary frame `V` is independent of `λ` with Haar
probability law. -/
theorem hasLaw_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      ((((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).restrict
        {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin p) ℂ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  have h := hasLaw_betaRatio_map_prod_haarProb (dimDivRank_complex_sub_one_lt h₁)
    (dimDivRank_complex_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat, dimDivRank_complex] at h

/-- **The Jacobi ensemble at `β = 2` as an eigenvalue law.** Let `A = X * Xᴴ` and `B = Y * Yᴴ`,
where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with independent standard complex
Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then the decreasing eigenvalue vector of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has as its law `p!` times the Jacobi ensemble at `β = 2`
with parameters `m₁ - p` and `m₂ - p` on the strictly decreasing chamber. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      ((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).restrict
        {x | StrictAnti x}) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, -, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, -, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  have h := hasLaw_orderedEigenvalues_betaRatio (dimDivRank_complex_sub_one_lt h₁)
    (dimDivRank_complex_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat, dimDivRank_complex] at h

/-- **The eigenvalue density of the ratio of complex Gaussian Gram matrices**, with its
normalization. Let `A = X * Xᴴ` and `B = Y * Yᴴ`, where `X` and `Y` are independent `p × m₁` and
`p × m₂` matrices with independent standard complex Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. Then
the decreasing eigenvalue vector of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the density
`p! Z⁻¹ ∏ᵢ xᵢ ^ (m₁ - p) (1 - xᵢ) ^ (m₂ - p) ∏_{i<j} |xᵢ - xⱼ| ^ 2` on the strictly decreasing
tuples with entries in `(0, 1)` and zero elsewhere, where
`Z = ∏_{j<p} (m₁ - p + j)! (m₂ - p + j)! (j + 1)! / (m₁ + m₂ - p + j)!`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex_withDensity (h₁ : p ≤ m₁)
    (h₂ : p ≤ m₂) (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      (volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}.indicator
        fun x ↦ ENNReal.ofReal (p ! / (∏ j ∈ Finset.range p,
          ((m₁ - p + j) ! * (m₂ - p + j) ! * (j + 1) ! / (m₁ + m₂ - p + j) ! : ℝ)) *
          (∏ i, x i ^ (m₁ - p) * (1 - x i) ^ (m₂ - p)) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2))) P := by
  have h := hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY
  rw [smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity,
    jacobiBetaPartition_beta_two_eq_prod_factorial h₁ h₂] at h
  simpa only [← Nat.cast_sub h₁, ← Nat.cast_sub h₂, rpow_natCast, rpow_two] using h

/-- **Symmetric statistics of the eigenvalues of the ratio of complex Gaussian Gram matrices.** Let
`A = X * Xᴴ` and `B = Y * Yᴴ`, where `X` and `Y` are independent `p × m₁` and `p × m₂` matrices with
independent standard complex Gaussian entries, `p ≤ m₁` and `p ≤ m₂`. A statistic of the eigenvalues
of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` that does not depend on their order has the law of the
same statistic of the Jacobi ensemble at `β = 2` with parameters `m₁ - p` and `m₂ - p`. -/
theorem hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) {E : Type*} [MeasurableSpace E] {F : (Fin p → ℝ) → E}
    (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    HasLaw (fun ω ↦ F (orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω)))))
      ((jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).map F) P :=
  HasLaw.fun_comp
    ⟨hF.aemeasurable, map_smul_restrict_setOf_strictAnti_jacobiBetaEnsemble _ _ _ hF hFσ⟩
    (hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY)

/-- **The one-dimensional ratio is a Beta variable.** Let `m₁, m₂ ≥ 1` and let `X` and `Y` be
independent `1 × m₁` and `1 × m₂` matrices with independent standard complex Gaussian entries. Then
the single eigenvalue of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`, where `A = X * Xᴴ` and
`B = Y * Yᴴ`, has the law `Beta(m₁, m₂)`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex_one
    {X : Ω → Matrix (Fin 1) (Fin m₁) ℂ} {Y : Ω → Matrix (Fin 1) (Fin m₂) ℂ} (h₁ : 1 ≤ m₁)
    (h₂ : 1 ≤ m₂) (hX : HasLaw X (ginibreComplex 1 m₁) P) (hY : HasLaw Y (ginibreComplex 1 m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))) 0)
      (betaMeasure m₁ m₂) P := by
  have h₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (1 : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY
    (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  rwa [jacobiBetaEnsemble_one_map_eval_zero _ (by rw [Nat.cast_one]; linarith)
    (by rw [Nat.cast_one]; linarith), Nat.cast_one, sub_add_cancel, sub_add_cancel] at h

end Complex

end TauCeti.Probability
