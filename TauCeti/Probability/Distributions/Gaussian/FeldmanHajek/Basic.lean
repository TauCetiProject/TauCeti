/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.SqrtRange
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Necessity
import TauCeti.Probability.Distributions.Gaussian.FeldmanHajek.Sufficiency

/-!
# The Feldman–Hájek theorem

Two Gaussian measures `μ` and `ν` on a separable real Hilbert space are either equivalent or
mutually singular. Let `R₁` and `R₂` be the square roots of their covariance operators, and `P` the
orthogonal projection onto `(ker R₁)ᗮ`, the closure of the range of `R₁`. The measures are
equivalent exactly when

* `R₁` and `R₂` have the same range;
* the difference of the means lies in that range;
* the operator `S` with `R₂ = R₁ S` and range in `(ker R₁)ᗮ`, which exists by the first condition
  and is unique, makes `S S† - P` a Hilbert–Schmidt operator.

On the closure of the range of `R₁`, the operator `S S† - P` is
`(R₁⁻¹ R₂) (R₁⁻¹ R₂)† - 1`, the operator of the usual statement. Compactness of `S S† - P` would
not be enough. In finite dimension the third condition always holds.

## Main results

* `ProbabilityTheory.IsGaussian.equivalent_or_mutuallySingular`: the dichotomy.
* `ProbabilityTheory.IsGaussian.equivalent_iff_feldmanHajek`: the criterion.

## References

* J. Feldman, *Equivalence and perpendicularity of Gaussian processes*, Pacific J. Math. 8 (1958),
  699–708.
* J. Hájek, *On a property of normal distributions of any stochastic process*, Czechoslovak Math.
  J. 8 (1958), 610–618.
* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Theorem 6.13, p. 531.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Theorem 2.51, p. 28.
-/

public section

open MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal

namespace ProbabilityTheory.IsGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Gaussian measures that are not mutually singular satisfy the three conditions of the
Feldman–Hájek criterion. -/
private theorem feldmanHajek_of_not_mutuallySingular {μ ν : Measure H} [IsGaussian μ]
    [IsGaussian ν] (h : ¬ μ ⟂ₘ ν) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    (centeredCovariance μ id).sqrtRange = (centeredCovariance ν id).sqrtRange ∧
      ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ∧
      ∃ S : H →L[ℝ] H,
        cfc Real.sqrt (centeredCovariance ν id) =
          cfc Real.sqrt (centeredCovariance μ id) ∘L S ∧
        (∀ x, S x ∈ (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ) ∧
        (S ∘L adjoint S - (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection :
          H →L[ℝ] H).hilbertSchmidtEnergy b ≠ ∞ := by
  have h' : ¬ ν ⟂ₘ μ := fun hs ↦ h hs.symm
  have hle := sqrtRange_le_sqrtRange_of_not_mutuallySingular h'
  obtain ⟨S, ⟨hS, hSker⟩, -⟩ := existsUnique_eq_comp_of_range_le_range
    (by simpa only [sqrtRange_def] using hle)
  exact ⟨(sqrtRange_le_sqrtRange_of_not_mutuallySingular h).antisymm hle,
    integral_sub_integral_mem_sqrtRange_of_not_mutuallySingular h, S, hS, hSker,
    hilbertSchmidtEnergy_ne_top_of_not_mutuallySingular h hS hSker b⟩

/-- **The Feldman–Hájek dichotomy**: two Gaussian measures on a separable real Hilbert space are
either equivalent or mutually singular. -/
theorem equivalent_or_mutuallySingular (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν] :
    (μ ≪ ν ∧ ν ≪ μ) ∨ μ ⟂ₘ ν := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨hrange, hmean, S, hS, hSker, hHS⟩ := feldmanHajek_of_not_mutuallySingular h b
  exact equivalent_of_hilbertSchmidtEnergy_ne_top hrange.le hmean hS hSker hHS

/-- **The Feldman–Hájek criterion.** Let `R₁` and `R₂` be the square roots of the covariance
operators of the Gaussian measures `μ` and `ν` on a separable real Hilbert space. The measures are
equivalent exactly when `R₁` and `R₂` have the same range, the difference of the means lies in it,
and the operator `S` with `R₂ = R₁ S` and range in `(ker R₁)ᗮ` has `S S† - P` Hilbert–Schmidt, `P`
the orthogonal projection onto `(ker R₁)ᗮ`. (Such an `S` exists and is unique when the ranges
agree, by `ContinuousLinearMap.existsUnique_eq_comp_of_range_le_range`.) -/
theorem equivalent_iff_feldmanHajek (μ ν : Measure H) [IsGaussian μ] [IsGaussian ν] {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    (μ ≪ ν ∧ ν ≪ μ) ↔
      (centeredCovariance μ id).sqrtRange = (centeredCovariance ν id).sqrtRange ∧
      ∫ x, x ∂μ - ∫ x, x ∂ν ∈ (centeredCovariance μ id).sqrtRange ∧
      ∃ S : H →L[ℝ] H,
        cfc Real.sqrt (centeredCovariance ν id) =
          cfc Real.sqrt (centeredCovariance μ id) ∘L S ∧
        (∀ x, S x ∈ (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ) ∧
        (S ∘L adjoint S - (cfc Real.sqrt (centeredCovariance μ id)).kerᗮ.starProjection :
          H →L[ℝ] H).hilbertSchmidtEnergy b ≠ ∞ := by
  refine ⟨fun h ↦ feldmanHajek_of_not_mutuallySingular (fun hs ↦ ?_) b,
    fun ⟨hrange, hmean, S, hS, hSker, hHS⟩ ↦
      equivalent_of_hilbertSchmidtEnergy_ne_top hrange.le hmean hS hSker hHS⟩
  exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    h.1 hs)

end ProbabilityTheory.IsGaussian
