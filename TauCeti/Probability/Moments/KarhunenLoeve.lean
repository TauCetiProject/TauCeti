/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EigenExpansion
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Probability.Moments.Covariance.Operator
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The truncation error of the Karhunen–Loève expansion

Let `u` be a random element of a real Hilbert space with mean `m`, and let `(λ, φ)` be an
eigen-expansion (`ContinuousLinearMap.IsEigenExpansion`) of its centered covariance operator.
For square-integrable `u` on a probability space, the classical Karhunen–Loève expansion
`u = m + ∑ⱼ ⟪u - m, φⱼ⟫ φⱼ` converges in mean square over the indices with `λⱼ > 0`.
Here we prove the finite truncation identity under weaker hypotheses. The mean-square error
for a finite set `S` of indices is `∑_{j ∉ S} λⱼ`, the sum of the omitted eigenvalues.

The computation concerns the law of `Y = u - m` alone, and holds for every almost everywhere
strongly measurable `Y`, centered or not, with Mathlib's uncentered covariance operator
`ProbabilityTheory.covarianceOperator (μ.map Y)`. Neither separability of the space nor finiteness
of the measure is assumed. If the second moment of `Y` is infinite, all the eigenvalues are `0`, and
so are the integrals, by convention.

## Main results

* `ContinuousLinearMap.IsEigenExpansion.hasSum_integral_norm_sq`: `∑ⱼ λⱼ = ∫ ‖Y‖² dμ` for the
  eigenvalues `λⱼ` of the uncentered covariance operator of the law of `Y`.
* `ContinuousLinearMap.IsEigenExpansion.hasSum_integral_norm_sub_sum_sq`: the truncation error for
  this uncentered covariance operator.
* `TauCeti.karhunenLoeve_truncation`: the truncation error of the Karhunen–Loève expansion of a
  random element.

## References

* G. J. Lord, C. E. Powell, T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge Texts in Applied Mathematics, Cambridge University Press, 2014, Theorem 5.28, p. 202,
  and Corollary 7.54, p. 294.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics 63,
  Springer, 2015, Theorem 11.4, p. 225.
* B. Braams, `lean-NASC`, <https://github.com/bjbraams/lean-NASC>, whose
  `NASC/GaussianApproximation/CovarianceAndGalerkin.lean` has the case of a Hilbert basis of
  eigenvectors.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

namespace ContinuousLinearMap.IsEigenExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → H} {lam : ℕ → ℝ} {φ : ℕ → H}

/-- **The second moment is the sum of the eigenvalues** of the uncentered covariance operator of
the law of `Y`. When the second moment of `Y` is infinite, both are `0` by convention. -/
theorem hasSum_integral_norm_sq (he : IsEigenExpansion (covarianceOperator (μ.map Y)) lam φ)
    (hm : AEStronglyMeasurable Y μ) : HasSum lam (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  have h := hm.nuclearENorm_covarianceOperator_map
  rw [he.nuclearENorm_eq_tsum] at h
  simpa only [ENNReal.toReal_ofReal (he.nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] using
    (CompleteLattice.summable.hasSum_iff.mpr h).toReal ENNReal.ofReal_ne_top

/-- **Truncation error for the uncentered covariance operator** of the law of `Y`. The integral of
the square of the norm of `Y - ∑_{j ∈ S, λⱼ > 0} ⟪Y, φⱼ⟫ φⱼ` is `∑_{j ∉ S} λⱼ`. When the second
moment of `Y` is infinite, all the `λⱼ` vanish and both sides are `0` by convention. -/
theorem hasSum_integral_norm_sub_sum_sq
    (he : IsEigenExpansion (covarianceOperator (μ.map Y)) lam φ)
    (hm : AEStronglyMeasurable Y μ) (S : Finset ℕ) :
    HasSum (fun j ↦ if j ∈ S then 0 else lam j)
      (∫ ω, ‖Y ω - ∑ j ∈ S, (if 0 < lam j then ⟪Y ω, φ j⟫ • φ j else 0)‖ ^ 2 ∂μ) := by
  have hsum := he.hasSum_integral_norm_sq hm
  have herr : ∫ ω, ‖Y ω - ∑ j ∈ S, (if 0 < lam j then ⟪Y ω, φ j⟫ • φ j else 0)‖ ^ 2 ∂μ =
      ∫ ω, ‖Y ω‖ ^ 2 ∂μ - ∑ j ∈ S, lam j := by
    by_cases h2 : MemLp Y 2 μ
    swap
    · rw [hm.aemeasurable.covarianceOperator_map_of_not_memLp h2] at he
      have h0 : lam = 0 := he.eigenvalue_unique (isEigenExpansion_zero φ)
      simp [h0]
    -- Bessel's identity for the orthonormal vectors `φ j`, `j ∈ S`, `0 < lam j`.
    have hbessel (x : H) : ‖x - ∑ j ∈ S, (if 0 < lam j then ⟪x, φ j⟫ • φ j else 0)‖ ^ 2 =
        ‖x‖ ^ 2 - ∑ j ∈ S with 0 < lam j, ⟪φ j, x⟫ ^ 2 := by
      have h := he.orthonormal.norm_sub_sum_inner_smul_sq (S.subtype fun j ↦ 0 < lam j) x
      rw [Finset.sum_subtype_eq_sum_filter fun j ↦ ⟪φ j, x⟫ • φ j,
        Finset.sum_subtype_eq_sum_filter fun j ↦ ‖⟪φ j, x⟫‖ ^ 2] at h
      simpa only [Finset.sum_filter, real_inner_comm x, Real.norm_eq_abs, sq_abs] using h
    have hint (j : ℕ) : Integrable (fun ω ↦ ⟪φ j, Y ω⟫ ^ 2) μ :=
      (h2.const_inner (φ j)).integrable_sq
    simp_rw [hbessel]
    rw [integral_sub h2.norm.integrable_sq (integrable_finsetSum _ fun j _ ↦ hint j),
      integral_finsetSum _ fun j _ ↦ hint j, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · simpa only [h2.covarianceOperator_map_inner, ← sq, RCLike.ofReal_real_eq_id, id_eq]
        using he.inner_apply_self hj
    · exact le_antisymm (he.nonneg j) (not_lt.1 hj)
  rw [herr]
  convert hsum.sub (hasSum_sum_of_ne_finset_zero (f := fun j ↦ if j ∈ S then lam j else 0)
    fun j hj ↦ ite_eq_right hj) using 1
  · ext j
    split_ifs <;> simp
  · simp [Finset.sum_ite_mem]

end ContinuousLinearMap.IsEigenExpansion

namespace TauCeti

open ContinuousLinearMap

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Truncation error of the Karhunen–Loève expansion.** Let `(λ, φ)` be an eigen-expansion of the
centered covariance operator of a random element `u` of a Hilbert space, and `m = ∫ u dP`. For every
finite set `S` of indices,
`∫ ‖u - m - ∑_{j ∈ S, λⱼ > 0} ⟪u - m, φⱼ⟫ φⱼ‖² dP = ∑_{j ∉ S} λⱼ`.
The indices with `λⱼ = 0` are left out of the truncation, because `φⱼ` is unconstrained there. When
`u - m` is not square integrable, all the `λⱼ` vanish and both sides are `0` by convention. -/
theorem karhunenLoeve_truncation (P : Measure Ω) (u : Ω → H) (hu : AEStronglyMeasurable u P)
    (lam : ℕ → ℝ) (φ : ℕ → H) (he : IsEigenExpansion (centeredCovariance P u) lam φ)
    (S : Finset ℕ) :
    HasSum (fun j ↦ if j ∈ S then 0 else lam j)
      (∫ ω, ‖u ω - ∫ ω', u ω' ∂P -
        ∑ j ∈ S, (if 0 < lam j then ⟪u ω - ∫ ω', u ω' ∂P, φ j⟫ • φ j else 0)‖ ^ 2 ∂P) := by
  rw [centeredCovariance_def] at he
  exact he.hasSum_integral_norm_sub_sum_sq (hu.sub aestronglyMeasurable_const) S

end TauCeti
