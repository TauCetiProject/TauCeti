/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.DeBruijn
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import TauCeti.InformationTheory.DifferentialEntropy.HeatFlow
import TauCeti.InformationTheory.FisherInformation.SmoothedDensity
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# Worked examples: the heat flow, de Bruijn's identity and Stam's inequality

These examples evaluate the heat-flow results on laws for which every quantity is explicit. Write
`h_t = h(μ ∗ N(0, t • 1))` for the differential entropy along the heat flow and `p_t` for the
smoothed density of `μ ∗ N(0, t • 1)`.

* For a Gaussian law `N(m, S)`, `h_t = (1/2) log ((2πe)^d det (S + t • 1))`. Differentiating this
  closed form with Jacobi's formula gives `(1/2) trace (S + t • 1)⁻¹`, and this is half the Fisher
  information of `p_t`: de Bruijn's identity, checked against a computation that does not use it.
* For the symmetric two-point law `(δ_{x₀} + δ_{-x₀}) / 2`, the smoothed density is
  `(φ_t(y - x₀) + φ_t(y + x₀)) / 2`. In positive dimension the law has entropy `⊥`; along the heat
  flow the entropy is finite at every positive time, strictly increasing, and tends to `⊥` as
  `t → 0⁺`.
* For Gaussian laws `N(m₁, S₁)` and `N(m₂, S₂)` smoothed at times `s` and `u`, the sum has Fisher
  information `trace (S₁ + S₂ + (s + u) • 1)⁻¹`. For point masses (`S₁ = S₂ = 0`) Stam's inequality
  `1/J(p) + 1/J(q) ≤ 1/J(r)` is an equality: both sides are `(s + u)/d`.

## References

* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.HeatFlowExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Gaussian laws along the heat flow -/

/-- The differential entropy of a Gaussian law along the heat flow:
`h(N(m, S) ∗ N(0, t • 1)) = (1/2) log ((2πe)^d det (S + t • 1))` for positive semidefinite `S` and
`t > 0`. -/
theorem differentialEntropy_multivariateGaussian_conv (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    differentialEntropy (multivariateGaussian m S ∗ multivariateGaussian 0 (t • 1)) =
      ((Real.log ((2 * π * exp 1) ^ Fintype.card ι * (S + t • 1).det) / 2 : ℝ) : EReal) := by
  rw [multivariateGaussian_conv_multivariateGaussian _ _ hS (Matrix.PosSemidef.one.smul ht.le),
    add_zero, differentialEntropy_multivariateGaussian (hS.posDef_add_smul_one ht)]

/-- **De Bruijn's identity for a Gaussian law, from the closed form.** Differentiating
`t ↦ (1/2) log ((2πe)^d det (S + t • 1))` with Jacobi's formula gives `(1/2) trace (S + t • 1)⁻¹`,
which is half the Fisher information of the smoothed density. -/
example (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ (differentialEntropy (multivariateGaussian m S ∗
        multivariateGaussian 0 (u • 1))).toReal)
      ((locationFisherInformation (smoothedDensity (multivariateGaussian m S) 1 √t)).toReal / 2)
      t := by
  set c : ℝ := (2 * π * exp 1) ^ Fintype.card ι
  have hc : 0 < c := by positivity
  have hA : (S + t • 1).PosDef := hS.posDef_add_smul_one ht
  -- Jacobi's formula for the curve `u ↦ S + u • 1`, whose derivative is the identity matrix.
  have hdet : HasDerivAt (fun u : ℝ ↦ (S + u • 1).det) ((S + t • 1).det * (S + t • 1)⁻¹.trace)
      t := by
    have hentry (i j : ι) :
        HasDerivAt (fun u : ℝ ↦ (S + u • 1) i j) ((1 : Matrix ι ι ℝ) i j) t := by
      simpa using ((hasDerivAt_id t).mul_const ((1 : Matrix ι ι ℝ) i j)).const_add (S i j)
    simpa only [Matrix.mul_one] using
      Matrix.hasDerivAt_det_of_entries hentry (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hlog := ((hdet.const_mul c).log (mul_pos hc hA.det_pos).ne').div_const 2
  have hJ : (locationFisherInformation
      (smoothedDensity (multivariateGaussian m S) 1 √t)).toReal = (S + t • 1)⁻¹.trace := by
    rw [locationFisherInformation_smoothedDensity_multivariateGaussian m hS
      (sqrt_pos.mpr ht).ne', sq_sqrt ht.le, ENNReal.toReal_ofReal hA.inv.posSemidef.trace_nonneg]
  rw [hJ]
  refine (hlog.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp [hA.det_pos.ne']
  · filter_upwards [lt_mem_nhds ht] with u hu
    rw [differentialEntropy_multivariateGaussian_conv m hS hu, EReal.toReal_coe]

/-! ### The symmetric two-point law -/

/-- The smoothed density of the symmetric two-point law `(δ_{x₀} + δ_{-x₀}) / 2` at time `t ≥ 0`
is the average `(φ_t(y - x₀) + φ_t(y + x₀)) / 2` of the two translated heat kernels. -/
example (x₀ : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ ι) :
    smoothedDensity ((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) 1 √t y =
      (multivariateGaussianPDFReal 0 (t • 1) (y - x₀) +
        multivariateGaussianPDFReal 0 (t • 1) (y + x₀)) / 2 := by
  simp only [smoothedDensity_apply, integral_smul_measure, integrable_dirac, eNorm_lt_top,
    integral_add_measure, integral_dirac, sq_sqrt ht, one_smul, sub_neg_eq_add]
  simp [div_eq_inv_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The symmetric two-point law `(δ_{x₀} + δ_{-x₀}) / 2` is a probability measure. -/
theorem isProbabilityMeasure_twoPoint (x₀ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) := by
  constructor
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

omit [DecidableEq ι] in
/-- The symmetric two-point law `(δ_{x₀} + δ_{-x₀}) / 2` has a finite second moment. -/
theorem memLp_id_twoPoint (x₀ : EuclideanSpace ℝ ι) :
    MemLp id 2 ((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) :=
  ((memLp_dirac (by simp)).add_measure (memLp_dirac (by simp))).smul_measure (by simp)

/-- In positive dimension, along the heat flow of the symmetric two-point law the differential
entropy tends to `⊥` as `t → 0⁺`, the entropy of the law itself, which has no density. -/
example [Nonempty ι] (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ differentialEntropy
        (((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) ∗
          multivariateGaussian 0 (t • 1)))
      (𝓝[>] 0) (𝓝 ⊥) := by
  have := isProbabilityMeasure_twoPoint x₀
  convert tendsto_differentialEntropy_conv_nhdsGT_zero (memLp_id_twoPoint x₀) using 2
  refine (differentialEntropy_eq_bot_of_countable (Set.countable_singleton x₀) ?_).symm
  simp

/-- Along the heat flow of the symmetric two-point law the differential entropy is a real number
at every positive time. -/
example (x₀ : EuclideanSpace ℝ ι) {t : ℝ} (ht : 0 < t) :
    differentialEntropy
        (((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) ∗
          multivariateGaussian 0 (t • 1)) ≠ ⊥ := by
  have := isProbabilityMeasure_twoPoint x₀
  rw [differentialEntropy_conv_multivariateGaussian (memLp_id_twoPoint x₀) ht]
  exact EReal.coe_ne_bot _

/-- In positive dimension, along the heat flow of the symmetric two-point law the differential
entropy is strictly increasing in time. -/
example [Nonempty ι] (x₀ : EuclideanSpace ℝ ι) :
    StrictMonoOn (fun t : ℝ ↦ differentialEntropy
        (((2⁻¹ : ℝ≥0∞) • (Measure.dirac x₀ + Measure.dirac (-x₀))) ∗
          multivariateGaussian 0 (t • 1)))
      (Set.Ioi 0) := by
  have := isProbabilityMeasure_twoPoint x₀
  exact strictMonoOn_differentialEntropy_conv (memLp_id_twoPoint x₀)

/-! ### Stam's inequality for Gaussian laws -/

/-- The Fisher information of the sum of Gaussian laws `N(m₁, S₁)` and `N(m₂, S₂)`, smoothed at
total time `s + u`, is `trace (S₁ + S₂ + (s + u) • 1)⁻¹`. -/
example (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef)
    (hS₂ : S₂.PosSemidef) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    locationFisherInformation
        (smoothedDensity (multivariateGaussian m₁ S₁ ∗ multivariateGaussian m₂ S₂) 1 √(s + u)) =
      ENNReal.ofReal (S₁ + S₂ + (s + u) • 1)⁻¹.trace := by
  rw [multivariateGaussian_conv_multivariateGaussian _ _ hS₁ hS₂,
    locationFisherInformation_smoothedDensity_multivariateGaussian _ (hS₁.add hS₂)
      (sqrt_pos.mpr (by positivity)).ne', sq_sqrt (by positivity)]

/-- **Equality in Stam's inequality for point masses.** In positive dimension `d`, the point masses
`δ_{m₁} = N(m₁, 0)` and `δ_{m₂} = N(m₂, 0)` smoothed at times `s` and `u` have Fisher informations
`d/s` and `d/u`, and their sum smoothed at time `s + u` has Fisher information `d/(s + u)`, so
`1/J(p) + 1/J(q) = 1/J(r)`. -/
example [Nonempty ι] (m₁ m₂ : EuclideanSpace ℝ ι) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    (locationFisherInformation (smoothedDensity (Measure.dirac m₁) 1 √s))⁻¹ +
        (locationFisherInformation (smoothedDensity (Measure.dirac m₂) 1 √u))⁻¹ =
      (locationFisherInformation
        (smoothedDensity (Measure.dirac m₁ ∗ Measure.dirac m₂) 1 √(s + u)))⁻¹ := by
  have hJ {v : ℝ} (hv : 0 < v) (m : EuclideanSpace ℝ ι) :
      (locationFisherInformation (smoothedDensity (Measure.dirac m) 1 √v))⁻¹ =
        ENNReal.ofReal (v / Fintype.card ι) := by
    rw [locationFisherInformation_smoothedDensity_dirac _ _ (sqrt_pos.mpr hv).ne', sq_sqrt hv.le,
      ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  rw [Measure.dirac_conv_dirac, hJ hs, hJ hu, hJ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_div]

end TauCeti.HeatFlowExamples
