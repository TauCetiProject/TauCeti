/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EigenExpansion
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Moments.Covariance.CenteredOperator

/-!
# The Karhunen–Loève coefficients of a Gaussian random element

Let `u` be a Gaussian random element of a real Hilbert space `H`, with mean `m`, and let
`(λ, φ)` be an eigen-expansion of its centered covariance operator
(`ContinuousLinearMap.IsEigenExpansion`). The normalized Karhunen–Loève coefficients
`ξⱼ = ⟪u - m, φⱼ⟫ / √λⱼ`, for the indices with `λⱼ > 0`, are independent standard normal random
variables. For a square-integrable `u` that is not Gaussian they have mean `0` and variance `1`
and are uncorrelated, but they need be neither normal nor independent.

## Main results

* `ProbabilityTheory.HasGaussianLaw.hasLaw_karhunenLoeve`: each `ξⱼ` with `λⱼ > 0` is standard
  normal.
* `ProbabilityTheory.HasGaussianLaw.iIndepFun_karhunenLoeve`: the `ξⱼ` with `λⱼ > 0` are
  independent.
* `TauCeti.karhunenLoeve_iIndepFun_of_isGaussian`: both statements together.

## References

* G. J. Lord, C. E. Powell, T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Theorem 5.28, p. 202, and Theorem 7.52, p. 293.
-/

public section

open ContinuousLinearMap MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → H} {lam : ℕ → ℝ} {φ : ℕ → H}

namespace ProbabilityTheory.HasGaussianLaw

/-- A random element whose covariance has a positive eigenvalue has a finite second moment. -/
private theorem memLp_two_of_isEigenExpansion (hu : AEMeasurable u P)
    (he : IsEigenExpansion (TauCeti.centeredCovariance P u) lam φ) {j : ℕ} (hj : 0 < lam j) :
    MemLp u 2 P :=
  TauCeti.memLp_two_of_centeredCovariance_ne_zero hu fun h ↦ hj.ne' <| by
    simpa [h] using (he.inner_apply_self hj).symm

/-- **The normalized Karhunen–Loève coefficients of a Gaussian random element are standard
normal**, at the indices of the positive eigenvalues. -/
theorem hasLaw_karhunenLoeve (hu : HasGaussianLaw u P)
    (he : IsEigenExpansion (TauCeti.centeredCovariance P u) lam φ) {j : ℕ} (hj : 0 < lam j) :
    HasLaw (fun ω ↦ ⟪u ω - ∫ ω', u ω' ∂P, φ j⟫ / √(lam j)) (gaussianReal 0 1) P := by
  have := hu.isProbabilityMeasure
  have h2 := memLp_two_of_isEigenExpansion hu.aemeasurable he hj
  have hvar : Var[fun ω ↦ ⟪φ j, u ω⟫; P] = lam j := by
    rw [← covariance_self (by fun_prop),
      ← TauCeti.inner_centeredCovariance_eq_covariance h2, he.inner_apply_self hj]
    simp
  have hlaw : HasLaw (fun ω ↦ ⟪φ j, u ω⟫)
      (gaussianReal ⟪φ j, ∫ ω, u ω ∂P⟫ (lam j).toNNReal) P := by
    refine ⟨by fun_prop, ?_⟩
    rw [← hvar, ← integral_inner (h2.integrable one_le_two)]
    exact (hu.map_fun (innerSL ℝ (φ j))).map_eq_gaussianReal
  have h := gaussianReal_div_const (gaussianReal_sub_const hlaw ⟪φ j, ∫ ω, u ω ∂P⟫) √(lam j)
  convert h using 2 with ω
  · rw [inner_sub_left, real_inner_comm (φ j), real_inner_comm (φ j)]
  · simp
  · rw [eq_comm, div_eq_one_iff_eq]
    · ext
      simp [Real.sq_sqrt hj.le, hj.le]
    · simpa [← NNReal.coe_ne_zero] using (Real.sqrt_pos.2 hj).ne'

/-- **The normalized Karhunen–Loève coefficients of a Gaussian random element are independent**, at
the indices of the positive eigenvalues. -/
theorem iIndepFun_karhunenLoeve (hu : HasGaussianLaw u P)
    (he : IsEigenExpansion (TauCeti.centeredCovariance P u) lam φ) :
    iIndepFun (fun (j : {j // 0 < lam j}) ω ↦ ⟪u ω - ∫ ω', u ω' ∂P, φ j⟫ / √(lam j)) P := by
  have := hu.isProbabilityMeasure
  have hi : iIndepFun (fun (j : {j // 0 < lam j}) ω ↦ ⟪φ j, u ω⟫) P := by
    have hG := hu.isGaussianProcess_apply fun j : {j // 0 < lam j} ↦ innerSL ℝ (φ j)
    simp only [innerSL_apply_apply] at hG
    refine hG.iIndepFun_iff_pairwise_covariance_eq_zero.2 fun i j hij ↦ ?_
    beta_reduce
    rw [← TauCeti.inner_centeredCovariance_eq_covariance
        (memLp_two_of_isEigenExpansion hu.aemeasurable he i.property),
      he.apply_eq_smul i.property, inner_smul_left,
      he.inner_eq_zero i.property j.property (Subtype.coe_ne_coe.2 hij), mul_zero]
  refine (hi.comp (fun j x ↦ (x - ⟪φ j, ∫ ω', u ω' ∂P⟫) / √(lam j)) fun j ↦ by fun_prop).congr
    fun j ↦ .of_forall fun ω ↦ ?_
  simp only [Function.comp_apply, inner_sub_left, real_inner_comm]

end ProbabilityTheory.HasGaussianLaw

namespace TauCeti

/-- **The Karhunen–Loève coefficients of a Gaussian random element.** Let `u` have a Gaussian law
and let `(λ, φ)` be an eigen-expansion of its centered covariance operator. The normalized
coefficients `⟪u - E u, φⱼ⟫ / √λⱼ`, over the indices with `λⱼ > 0`, are independent and standard
normal. -/
theorem karhunenLoeve_iIndepFun_of_isGaussian (P : Measure Ω) (u : Ω → H) (hu : HasGaussianLaw u P)
    (lam : ℕ → ℝ) (φ : ℕ → H) (he : IsEigenExpansion (centeredCovariance P u) lam φ) :
    iIndepFun (fun (j : {j // 0 < lam j}) ω ↦ ⟪u ω - ∫ ω', u ω' ∂P, φ j⟫ / √(lam j)) P ∧
      ∀ j : {j // 0 < lam j},
        P.map (fun ω ↦ ⟪u ω - ∫ ω', u ω' ∂P, φ j⟫ / √(lam j)) = gaussianReal 0 1 :=
  ⟨hu.iIndepFun_karhunenLoeve he, fun j ↦ (hu.hasLaw_karhunenLoeve he j.property).map_eq⟩

end TauCeti
