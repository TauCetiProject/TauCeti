/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.SqrtRange
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Basic

/-!
# Equivalence of Gaussian measures with covariances diagonal in a common basis

Let `μ` and `ν` be Gaussian measures on a real Hilbert space, with means `m₁` and `m₂`, whose
covariance operators are diagonal in the same Hilbert basis `b`, with positive eigenvalues `a₁ᵢ` and
`a₂ᵢ`. (The space is then separable.) The Feldman–Hájek criterion then reduces to two series: `μ`
and `ν` are equivalent exactly when

`∑ᵢ (a₂ᵢ / a₁ᵢ - 1)² < ∞` and `∑ᵢ ⟪m₁ - m₂, bᵢ⟫² / a₁ᵢ < ∞`.

By the dichotomy `ProbabilityTheory.IsGaussian.equivalent_or_mutuallySingular` they are mutually
singular when one of the series diverges.

## Main results

* `MeasureTheory.Measure.equivalent_iff_of_diagonal`: the criterion.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Example 6.17, p. 532.
-/

public section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory.Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable [MeasurableSpace H] [BorelSpace H]

/-- **Equivalence of Gaussian measures with covariances diagonal in a common basis.** If the
covariance operators of the Gaussian measures `μ` and `ν` are diagonal in the Hilbert basis `b`,
with positive eigenvalues `a₁ᵢ` and `a₂ᵢ`, then `μ` and `ν` are equivalent exactly when
`∑ᵢ (a₂ᵢ / a₁ᵢ - 1)² < ∞` and `∑ᵢ ⟪m₁ - m₂, bᵢ⟫² / a₁ᵢ < ∞`, where `m₁` and `m₂` are the means. -/
theorem equivalent_iff_of_diagonal (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν]
    {ι : Type*} (b : HilbertBasis ι ℝ H) (a₁ a₂ : ι → ℝ) (ha₁ : ∀ i, 0 < a₁ i)
    (ha₂ : ∀ i, 0 < a₂ i) (h₁ : ∀ i, centeredCovariance μ id (b i) = a₁ i • b i)
    (h₂ : ∀ i, centeredCovariance ν id (b i) = a₂ i • b i) :
    (μ ≪ ν ∧ ν ≪ μ) ↔
      Summable (fun i ↦ (a₂ i / a₁ i - 1) ^ 2) ∧
        Summable (fun i ↦ ⟪(∫ x, x ∂μ) - ∫ x, x ∂ν, b i⟫ ^ 2 / a₁ i) := by
  have := b.separableSpace_iff_countable.2 (b.countable_of_centeredCovariance_apply_eq_smul ha₁ h₁)
  have := UniformSpace.secondCountable_of_separable H
  have hmean : ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ↔
      Summable (fun i ↦ ⟪(∫ x, x ∂μ) - ∫ x, x ∂ν, b i⟫ ^ 2 / a₁ i) := by
    simp [b.mem_sqrtRange_iff h₁, (ha₁ _).not_ge, real_inner_comm]
  have hHS {S : H →L[ℝ] H} (hS : cfc Real.sqrt (centeredCovariance ν id) =
      cfc Real.sqrt (centeredCovariance μ id) ∘L S) :
      (S ∘L adjoint S - (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection :
        H →L[ℝ] H).hilbertSchmidtEnergy b ≠ ∞ ↔ Summable fun i ↦ (a₂ i / a₁ i - 1) ^ 2 := by
    simp only [hilbertSchmidtEnergy_ne_top_iff_summable, norm_smul, b.orthonormal.1, mul_one,
      b.comp_adjoint_sub_starProjection_apply ha₁ (fun i ↦ (ha₂ i).le) h₁ h₂ hS,
      Real.norm_eq_abs, sq_abs]
  rw [IsGaussian.equivalent_iff_feldmanHajek μ ν b, hmean]
  constructor
  · rintro ⟨-, hm, S, hS, -, h⟩
    exact ⟨(hHS hS).1 h, hm⟩
  · rintro ⟨hq, hm⟩
    -- The ratios of the eigenvalues tend to `1`, so they and their inverses are bounded.
    have hlim : Tendsto (fun i ↦ a₂ i / a₁ i) Filter.cofinite (𝓝 1) := by
      have h : Tendsto (fun i ↦ |a₂ i / a₁ i - 1|) Filter.cofinite (𝓝 0) := by
        simpa [Real.sqrt_sq_eq_abs] using hq.tendsto_cofinite_zero.sqrt
      simpa using ((tendsto_zero_iff_abs_tendsto_zero _).2 h).add_const 1
    obtain ⟨K₁, hK₁⟩ := hlim.bddAbove_range_of_cofinite
    obtain ⟨K₂, hK₂⟩ := (hlim.inv₀ one_ne_zero).bddAbove_range_of_cofinite
    have hle₂ (i : ι) : a₂ i ≤ K₁ * a₁ i := (div_le_iff₀ (ha₁ i)).1 (hK₁ ⟨i, rfl⟩)
    have hle₁ (i : ι) : a₁ i ≤ K₂ * a₂ i := by
      rw [← div_le_iff₀ (ha₂ i), ← inv_div]
      exact hK₂ ⟨i, rfl⟩
    have h12 := b.sqrtRange_le_sqrtRange h₁ h₂ (fun i ↦ (ha₂ i).le) hle₁
    have h21 := b.sqrtRange_le_sqrtRange h₂ h₁ (fun i ↦ (ha₁ i).le) hle₂
    obtain ⟨S, ⟨hS, hSker⟩, -⟩ := existsUnique_eq_comp_of_range_le_range
      (by simpa only [sqrtRange_def] using h21)
    exact ⟨h12.antisymm h21, hm, S, hS, hSker, (hHS hS).2 hq⟩

end MeasureTheory.Measure
