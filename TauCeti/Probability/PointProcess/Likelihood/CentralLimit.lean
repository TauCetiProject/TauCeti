/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.PointProcess.Finite.Poisson.Integral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.CentralLimitTheorem.CharacteristicExponent

/-!
# The central limit theorem for Poisson integrals

For a triangular scheme of intensities `Λ n`, windows `W n` and functions `f n` with identity
covariance, `∫_{W n} ⟨v, f n⟩² dΛ n = ‖v‖²`, the Lindeberg condition
`∫_{W n ∩ {‖f n‖ > ε}} ‖f n‖² dΛ n → 0` gives convergence in distribution of the Poisson integrals
to the standard Gaussian: by `TauCeti.tendsto_integral_cexp_sub_one_sub_of_lindeberg`, applied to
the functions `⟨t, f n⟩`, the exponent of the characteristic function at `t` tends to `-‖t‖²/2`.

## Main results

* `TauCeti.tendstoInDistribution_poissonIntegral_stdGaussian`: the Lindeberg central limit theorem
  in a finite-dimensional real inner product space.
* `TauCeti.tendstoInDistribution_poissonIntegral`: the same statement in `EuclideanSpace ℝ ι`, with
  limit `multivariateGaussian 0 1`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.2 and the Lindeberg condition (1.21), p. 26.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Lindeberg central limit theorem for Poisson integrals.** For windows on which the
intensities are diffuse and the Poisson laws are probability measures (so the windows have finite
mass), suppose `f n` is a.e. strongly measurable on its window with identity covariance.
The Lindeberg condition gives convergence in distribution of the Poisson integrals to the
standard Gaussian. -/
theorem tendstoInDistribution_poissonIntegral_stdGaussian [MeasurableEq S]
    (Λ : ℕ → Measure S) (W : ℕ → Set S) [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))] (f : ℕ → S → E)
    (hfm : ∀ n, AEStronglyMeasurable (f n) ((Λ n).restrict (W n)))
    (hcov : ∀ n (v : E), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (stdGaussian E) := by
  have hW (n : ℕ) : Λ n (W n) ≠ ∞ :=
    (isProbabilityMeasure_poissonConfigLaw_iff _ _).1 inferInstance
  have hf2 (n : ℕ) : MemLp (f n) 2 ((Λ n).restrict (W n)) :=
    (hfm n).memLp_two_of_integral_norm_inner_sq_eq (𝕜 := ℝ) fun v ↦ by
      simpa using hcov n v
  have hi (n : ℕ) : IntegrableOn (f n) (W n) (Λ n) :=
    have : IsFiniteMeasure ((Λ n).restrict (W n)) := isFiniteMeasure_restrict.2 (hW n)
    (hf2 n).integrable one_le_two
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ ((integrable_poissonIntegral_iff (hW n)).2 (hi n)).aemeasurable)
    aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_stdGaussian]
  have hL' : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2
      ∂(Λ n).restrict (W n)) atTop (𝓝 0) := fun ε hε ↦ by
    have hs (n : ℕ) : NullMeasurableSet {u | ε < ‖f n u‖} ((Λ n).restrict (W n)) :=
      nullMeasurableSet_lt aemeasurable_const (hfm n).norm.aemeasurable
    simpa only [Measure.restrict_restrict₀ (hs _), Set.inter_comm] using hL ε hε
  have hlim := tendsto_integral_cexp_sub_one_sub_of_lindeberg (V := ‖t‖ ^ 2)
    (.of_forall fun n ↦ (hf2 n).const_inner t) (by simp only [hcov, tendsto_const_nhds])
    fun ε hε ↦ tendsto_lintegral_inner_of_lindeberg hL' t hε
  rw [← Complex.ofReal_pow, neg_div]
  simp only [charFun_map_poissonIntegral (hW _) (hi _)]
  simpa only [neg_div, Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hlim

/-- **Lindeberg central limit theorem for Poisson integrals** in `EuclideanSpace ℝ ι`, with
the standard Gaussian written as `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_poissonIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableEq S] (Λ : ℕ → Measure S) (W : ℕ → Set S)
    [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))]
    (f : ℕ → S → EuclideanSpace ℝ ι)
    (hfm : ∀ n, AEStronglyMeasurable (f n) ((Λ n).restrict (W n)))
    (hcov : ∀ n (v : EuclideanSpace ℝ ι), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (multivariateGaussian 0 1) := by
  simpa only [multivariateGaussian_zero_one] using
    tendstoInDistribution_poissonIntegral_stdGaussian Λ W f hfm hcov hL

end TauCeti
