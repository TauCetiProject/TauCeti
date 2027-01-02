/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.Matrix.L2OpNorm.Congruence
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Moments.Covariance.LinearImage

/-!
# A uniform central limit theorem for bounded summands

The multivariate Lindeberg–Feller theorem concerns one triangular array at a time. When the
summands are bounded, the convergence is uniform over all arrays, over arbitrary probability
spaces: for a fixed covariance matrix `S` and a fixed bounded continuous function `f`, the
expectation of `f (∑ i, X i)` is as close as desired to the integral of `f` against `N(0, S)`, as
soon as the `X i` are independent and centred, their covariance matrices sum to `S`, and they are
almost surely bounded by a sufficiently small `η` that depends on `S`, `f` and the precision only.
The proof is by contradiction: arrays violating the conclusion for `η = 1 / (n + 1)` would form a
triangular array that contradicts the theorem of Lindeberg and Feller.

For independent centred vectors `Y i` bounded by a fixed `M`, with covariance sum `V`, the
normalised summands `A (Y i)`, where `A * V * Aᵀ = S`, are small once `V` is large in the Loewner
order. So the normalised sums are close to `N(0, S)` uniformly over all such arrays with
`s • 1 ≤ V`, `s` large. This is the form used when the array is drawn at random, for instance
conditionally on a boundary condition.

## Main results

* `Matrix.exists_forall_norm_integral_sum_sub_le`: the uniform central limit theorem for small
  summands with covariance sum `S`.
* `Matrix.exists_forall_norm_integral_toEuclideanLin_sum_sub_le`: the uniform central limit
  theorem for normalised sums of bounded summands with a large covariance sum.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Sections 27 and 29.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology BoundedContinuousFunction

universe u v

open TauCeti

namespace Matrix

variable {𝕜 κ κ' : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- **Uniform central limit theorem for small summands.** Let `S` be a matrix, `f` a bounded
continuous function and `ε > 0`. There is `η > 0` such that for all finitely many independent
centred random vectors `X i`, on any probability space, whose covariance matrices sum to `S` and
which are almost surely bounded by `η`, the expectation of `f (∑ i, X i)` differs from the integral
of `f` against `N(0, S)` by at most `ε`. -/
theorem exists_forall_norm_integral_sum_sub_le (S : Matrix κ κ ℝ)
    (f : EuclideanSpace ℝ κ →ᵇ 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type v} [Fintype ι] (X : ι → Ω → EuclideanSpace ℝ κ),
      (∀ i, AEMeasurable (X i) P) → iIndepFun X P → (∀ i, ∫ ω, X i ω ∂P = 0) →
      ∑ i, covMatrix (P.map (X i)) = S → (∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ η) →
      ‖∫ ω, f (∑ i, X i ω) ∂P - ∫ x, f x ∂multivariateGaussian 0 S‖ ≤ ε := by
  by_contra! h
  -- a sequence of arrays with bounds `(n + 1)⁻¹` that violate the conclusion
  choose Ω mΩ P hP ι hι X hX hindep hmean hcov hbdd hlt using
    fun n : ℕ ↦ h ((n : ℝ) + 1)⁻¹ (by positivity)
  have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hclt := tendstoInDistribution_sum_of_lindeberg (S := S) (Z := id)
    (μ' := multivariateGaussian 0 S) hindep
    (fun n i ↦ .of_bound (hX n i).aestronglyMeasurable _ (hbdd n i)) hmean
    (by simp only [hcov, tendsto_const_nhds]) (fun δ hδ ↦ ?_) .id
  · have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto 𝕜
      hclt.forall_aemeasurable hclt.aemeasurable_limit).1 hclt f
    obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_lt_const hε).exists
    exact (hlt n).not_gt hn
  · -- the summands of the Lindeberg condition vanish once the bound is below `δ`
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hzero.eventually_lt_const hδ] with n hn
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [Measure.restrict_eq_zero.2, integral_zero_measure]
    exact measure_eq_zero_iff_ae_notMem.2 <| (hbdd n i).mono fun ω hω ↦ (hω.trans_lt hn).not_gt

/-- **Uniform central limit theorem for bounded summands.** Let `S` be a matrix, `M` a bound, `f` a
bounded continuous function and `ε > 0`. There is `s > 0` such that for all finitely many
independent centred random vectors `Y i`, on any probability space, which are almost surely bounded
by `M` and whose covariance matrices have a sum `V` with `s • 1 ≤ V` in the Loewner order, and for
every matrix `A` with `A * V * Aᵀ = S`, the expectation of `f (A (∑ i, Y i))` differs from the
integral of `f` against `N(0, S)` by at most `ε`. -/
theorem exists_forall_norm_integral_toEuclideanLin_sum_sub_le (S : Matrix κ' κ' ℝ) (M : ℝ)
    (f : EuclideanSpace ℝ κ' →ᵇ 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type v} [Fintype ι] (Y : ι → Ω → EuclideanSpace ℝ κ) (A : Matrix κ' κ ℝ),
      (∀ i, AEMeasurable (Y i) P) → iIndepFun Y P → (∀ i, ∫ ω, Y i ω ∂P = 0) →
      (∀ i, ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ M) →
      (∑ i, covMatrix (P.map (Y i)) - s • (1 : Matrix κ κ ℝ)).PosSemidef →
      A * (∑ i, covMatrix (P.map (Y i))) * Aᵀ = S →
      ‖∫ ω, f (A.toEuclideanLin (∑ i, Y i ω)) ∂P - ∫ x, f x ∂multivariateGaussian 0 S‖ ≤ ε := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨η, hη, h⟩ := exists_forall_norm_integral_sum_sub_le.{u, v} S f hε
  refine ⟨(M ^ 2 + 1) * (‖S‖ + 1) / η ^ 2, by positivity, ?_⟩
  intro Ω _ P _ ι _ Y A hY hindep hmean hbdd hV hA
  have hAm : Measurable A.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hL2 (i) : MemLp (Y i) 2 P := .of_bound (hY i).aestronglyMeasurable _ (hbdd i)
  simp only [map_sum]
  refine h P (fun i ω ↦ A.toEuclideanLin (Y i ω)) (fun i ↦ hAm.comp_aemeasurable (hY i))
    (hindep.comp _ fun _ ↦ hAm) (fun i ↦ ?_) ?_ fun i ↦ ?_
  · have := (LinearMap.toContinuousLinearMap A.toEuclideanLin).integral_comp_comm
      ((hL2 i).integrable one_le_two)
    simpa [hmean i] using this
  · rw [← hA, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hL2 i).covMatrix_map_toEuclideanLin_comp A
  · filter_upwards [hbdd i] with ω hω
    have hAS := Matrix.mul_l2_opNorm_sq_le_l2_opNorm_mul_mul_conjTranspose hV A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA] at hAS
    have hAη : ‖A‖ ^ 2 * (M ^ 2 + 1) ≤ η ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hAS
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ‖S‖ + 1)
      nlinarith [sq_nonneg η]
    have hbound : ‖A.toEuclideanLin (Y i ω)‖ ≤ ‖A‖ * ‖Y i ω‖ := by
      simpa only [Matrix.toLpLin_apply, WithLp.toLp_ofLp] using A.l2_opNorm_mulVec (Y i ω).ofLp
    refine hbound.trans (abs_le_of_sq_le_sq' ?_ hη.le).2
    calc (‖A‖ * ‖Y i ω‖) ^ 2 = ‖A‖ ^ 2 * ‖Y i ω‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖A‖ ^ 2 * (M ^ 2 + 1) := by
        have : ‖Y i ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
        gcongr
        linarith
      _ ≤ η ^ 2 := hAη

end Matrix
