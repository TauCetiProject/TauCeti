/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Location

import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Relative entropy between Gaussian laws

For variances `u, v ≠ 0`, the relative entropy `klDiv (gaussianReal a u) (gaussianReal b v)` is
`(u / v - 1 - log (u / v)) / 2 + (a - b) ^ 2 / (2 v)`.
The first summand compares the variances and vanishes exactly when `u = v`, since
`log x ≤ x - 1`; the second compares the means on the scale of the reference variance `v`.

Both laws have positive densities with respect to Lebesgue measure, so their log-likelihood ratio
is, almost everywhere, the difference of the logarithms of the two densities
(`TauCeti.llr_add_llr`). This difference is a quadratic polynomial in `x`, and its mean under
`N(a, u)` follows from the first two centred moments of `N(a, u)`.

On Euclidean space, the isotropic Gaussian laws `N(a, u • 1)` and `N(b, v • 1)` are products of
real Gaussian laws of variances `u` and `v`, transported along `WithLp.toLp 2`
(`TauCeti.Probability.multivariateGaussian_smul_one_eq_map_pi`). Relative entropy is invariant
under that measurable equivalence and tensorizes over finite products (`TauCeti.klDiv_pi`), so the
divergence is the sum of the coordinate divergences,
`d / 2 * (u / v - 1 - log (u / v)) + ‖a - b‖ ^ 2 / (2 v)` in dimension `d`.

Two isotropic Gaussian laws `N(a, v • 1)` and `N(b, v • 1)` of a common variance have the same
normalising constant, so their log-likelihood ratio is `x ↦ (‖x - a‖² - ‖x - b‖²) / (2 v)`, an
affine function of `x`. Its integral against any law `ν` with a first moment and mean `b` is
therefore `‖a - b‖² / (2 v)`, the same as against `N(b, v • 1)`, and Csiszár's identity
(`TauCeti.klDiv_eq_klDiv_add_klDiv`) gives
`klDiv ν N(a, v • 1) = klDiv ν N(b, v • 1) + ‖a - b‖² / (2 v)`: moving the centre of an isotropic
Gaussian reference away from the mean of `ν` costs exactly the squared distance over `2 v`. When
`ν` is not absolutely continuous with respect to these mutually absolutely continuous references,
both sides are infinite.

When one of the two laws is a point mass, the Gaussian law with zero covariance, and the other
has positive definite covariance, the divergence is infinite in positive dimension: the
nondegenerate law charges no point, while the point mass is carried by one.

The Gaussian sequence laws `⊗ⱼ N(θⱼ, ε²)` and `⊗ⱼ N(θ'ⱼ, ε²)` with `ε ≠ 0` and `θ - θ'`
finitely supported have the same factors off the support, so their divergence, the sum of the
coordinate divergences (`TauCeti.klDiv_infinitePi`), is a finite sum over the support.

## Main statements

* `Real.klDiv_gaussianReal_gaussianReal`: the relative entropy between real Gaussian laws.
* `Real.klDiv_gaussianReal`: its case of a common variance.
* `MeasureTheory.Integrable.ofReal_mul_integral_sub_le_klDiv_gaussianReal`: a lower bound for the
  relative entropy of a probability measure with a first moment with respect to `N(a, v)`, linear in
  its mean.
* `Real.iInf_max_klDiv_gaussianReal`: for `v ≠ 0`, the infimum over probability measures `ξ` of the
  larger of the relative entropies of `ξ` with respect to `N(a, v)` and `N(b, v)` is
  `(a - b) ^ 2 / (8 v)`.
* `TauCeti.klDiv_multivariateGaussian_smul_one`: the relative entropy between isotropic Gaussian
  laws on Euclidean space.
* `TauCeti.klDiv_multivariateGaussian`: its case of a common variance.
* `TauCeti.klDiv_gaussianLocationKernel`: the relative entropy in a Gaussian location experiment.
* `TauCeti.llr_multivariateGaussian_ae_eq`: the log-likelihood ratio between isotropic Gaussian
  laws of a common variance.
* `TauCeti.klDiv_multivariateGaussian_eq_add`: the relative entropy of a law with a first moment
  with respect to an isotropic Gaussian reference is that with respect to the reference centred at
  its mean, plus the squared distance between the centres over twice the variance.
* `TauCeti.klDiv_multivariateGaussian_dirac`, `TauCeti.klDiv_dirac_multivariateGaussian`: the
  relative entropy between a nondegenerate Gaussian law and a point mass, in either order, is
  infinite.
* `TauCeti.klDiv_infinitePi_gaussianReal_of_variance_ne_zero`,
  `TauCeti.klDiv_infinitePi_gaussianReal`: the relative entropy between Gaussian sequence laws
  with nonzero variance `v`, or nonzero noise level `ε`, whose means differ in finitely many
  coordinates.

## References

* S. Kullback, *Information Theory and Statistics*, Wiley, 1959, Chapter 9, for the divergence
  between multivariate normal laws.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Corollary 2.1(i),
  p. 87, for unit variance.
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. **3** (1975), 146–158, for the identity behind the change of centre.

The common-variance statements `Real.klDiv_gaussianReal` and `TauCeti.klDiv_multivariateGaussian`,
and the reduction of the isotropic case to its coordinates by tensorization, are adapted from the
lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Nonparametric/LowerBounds/Gaussian.lean`, theorems `CKSD.klDiv_gaussianReal_gaussianReal`
(common variance, by exponential tilting) and `CKSD.klDiv_pi_gaussianReal`. The formula for
different variances and its density-based proof on the real line are not drawn from it.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-- Under `N(a, u)` with `u ≠ 0`, the log-likelihood ratio against `N(b, v)` with `v ≠ 0` is
almost everywhere the difference of the logarithms of the two densities. -/
private theorem llr_gaussianReal_ae_eq (a b : ℝ) {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) :
    llr (gaussianReal a u) (gaussianReal b v) =ᵐ[gaussianReal a u]
      fun x ↦ log (gaussianPDFReal a u x) - log (gaussianPDFReal b v x) := by
  have hμ := gaussianReal_absolutelyContinuous a hu
  have hdens (m : ℝ) (w : ℝ≥0) :
      llr (gaussianReal m w) volume =ᵐ[volume] fun x ↦ log (gaussianPDFReal m w x) := by
    filter_upwards [rnDeriv_gaussianReal m w] with x hx
    simp [llr_def, hx, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m w x)]
  filter_upwards [llr_add_llr (hμ.trans (gaussianReal_absolutelyContinuous' b hv)) hμ,
    hμ.ae_le (hdens a u), hμ.ae_le (hdens b v)] with x hx hxa hxb
  rw [← hxa, ← hxb, ← hx, Pi.add_apply, add_sub_cancel_right]

/-- **Relative entropy between real Gaussian laws.** For variances `u, v ≠ 0`,
`klDiv N(a, u) N(b, v) = (u / v - 1 - log (u / v)) / 2 + (a - b) ^ 2 / (2 v)`. -/
theorem _root_.Real.klDiv_gaussianReal_gaussianReal (a b : ℝ) {u v : ℝ≥0} (hu : u ≠ 0)
    (hv : v ≠ 0) :
    klDiv (gaussianReal a u) (gaussianReal b v) =
      ENNReal.ofReal ((u / v - 1 - log (u / v)) / 2 + (a - b) ^ 2 / (2 * v)) := by
  set μ := gaussianReal a u
  have huR : (0 : ℝ) < u := by positivity
  have hvR : (0 : ℝ) < v := by positivity
  have hμν : μ ≪ gaussianReal b v :=
    (gaussianReal_absolutelyContinuous a hu).trans (gaussianReal_absolutelyContinuous' b hv)
  -- The log-likelihood ratio is a quadratic polynomial in the centred variable `x - a`.
  set c₁ : ℝ := (a - b) / v
  set c₂ : ℝ := 1 / (2 * v) - 1 / (2 * u)
  set K : ℝ := (log v - log u) / 2 + (a - b) ^ 2 / (2 * v)
  have hpoly : (fun x ↦ log (gaussianPDFReal a u x) - log (gaussianPDFReal b v x)) =
      fun x ↦ c₂ * (x - a) ^ 2 + (c₁ * (x - a) + K) := by
    ext x
    simp only [Probability.log_gaussianPDFReal, log_mul (by positivity : (2 * π : ℝ) ≠ 0) huR.ne',
      log_mul (by positivity : (2 * π : ℝ) ≠ 0) hvR.ne', c₁, c₂, K]
    field_simp
    ring
  have hllr := (llr_gaussianReal_ae_eq a b hu hv).trans (Filter.EventuallyEq.of_eq hpoly)
  have hmem : MemLp (fun x ↦ x - a) 2 μ := (memLp_id_gaussianReal 2).sub (memLp_const a)
  have hsq : Integrable (fun x ↦ c₂ * (x - a) ^ 2) μ := hmem.integrable_sq.const_mul c₂
  have hlin : Integrable (fun x ↦ c₁ * (x - a)) μ :=
    (hmem.integrable one_le_two).const_mul c₁
  have hlinK : Integrable (fun x ↦ c₁ * (x - a) + K) μ := hlin.add (integrable_const K)
  have hint : Integrable (llr μ (gaussianReal b v)) μ :=
    (integrable_congr hllr).2 (hsq.add hlinK)
  -- The centred moments of `N(a, u)` are `∫ (x - a) = 0` and `∫ (x - a) ^ 2 = u`.
  have hm₁ : ∫ x, (x - a) ∂μ = 0 := by
    simpa using Probability.integral_sub_pow_two_mul_add_one_gaussianReal a u 0
  have hm₂ : ∫ x, (x - a) ^ 2 ∂μ = u := by
    simpa using Probability.integral_sub_pow_two_mul_gaussianReal a u 1
  rw [klDiv_of_ac_of_integrable hμν hint, integral_congr_ae hllr, integral_add hsq hlinK,
    integral_add hlin (integrable_const K), integral_const_mul, integral_const_mul, hm₁, hm₂]
  simp only [probReal_univ, integral_const, smul_eq_mul, one_mul, c₁, c₂, K]
  congr 1
  rw [log_div huR.ne' hvR.ne']
  field_simp
  ring

/-- The relative entropy between real Gaussian laws with a common nonzero variance `v` is
`(a - b) ^ 2 / (2 v)`. -/
theorem _root_.Real.klDiv_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal a v) (gaussianReal b v) = ENNReal.ofReal ((a - b) ^ 2 / (2 * v)) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simpa [hvR] using Real.klDiv_gaussianReal_gaussianReal a b hv hv

/-- **A lower bound for the relative entropy with respect to a Gaussian law.** Let `ξ` be a
probability measure on `ℝ` with a first moment. For every slope `c`, the relative entropy of `ξ`
with respect to `N(a, v)` is at least `c * ∫ x ∂ξ - (a * c + v * c ^ 2 / 2)`. This is the
Donsker–Varadhan bound for the function `x ↦ c * x`, whose log-Laplace transform under `N(a, v)` is
`a * c + v * c ^ 2 / 2`. -/
theorem _root_.MeasureTheory.Integrable.ofReal_mul_integral_sub_le_klDiv_gaussianReal
    {ξ : Measure ℝ} [IsProbabilityMeasure ξ] (hξ : Integrable id ξ) (a : ℝ) (v : ℝ≥0) (c : ℝ) :
    ENNReal.ofReal (c * ∫ x, x ∂ξ - (a * c + v * c ^ 2 / 2)) ≤ klDiv ξ (gaussianReal a v) := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := a) (v := v)) c
  simp only [mgf, id_eq] at hmgf
  have hle := ofReal_integral_sub_log_integral_exp_le_klDiv (hξ.const_mul c)
    (integrable_exp_mul_gaussianReal (μ := a) (v := v) c)
  simp only [id_eq] at hle
  rwa [hmgf, log_exp, integral_const_mul] at hle

/-- **Gaussian laws.** For a variance `v ≠ 0`, the infimum of
`max (klDiv ξ N(a, v)) (klDiv ξ N(b, v))` over probability measures `ξ` is `(a - b) ^ 2 / (8 v)`.
By `Real.klDiv_gaussianReal`, the midpoint `N((a + b) / 2, v)` has this value. -/
theorem _root_.Real.iInf_max_klDiv_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ⨅ (ξ : Measure ℝ) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (gaussianReal a v)) (klDiv ξ (gaussianReal b v)) =
      ENNReal.ofReal ((a - b) ^ 2 / (8 * v)) := by
  refine le_antisymm (iInf₂_le_of_le (gaussianReal ((a + b) / 2) v) inferInstance ?_)
    (le_iInf₂ fun ξ _ ↦ ?_)
  · rw [Real.klDiv_gaussianReal _ _ hv, Real.klDiv_gaussianReal _ _ hv]
    refine max_le ?_ ?_ <;> refine (congrArg ENNReal.ofReal ?_).le <;> field_simp <;> ring
  by_cases htop : max (klDiv ξ (gaussianReal a v)) (klDiv ξ (gaussianReal b v)) = ∞
  · exact htop ▸ le_top
  have ha : klDiv ξ (gaussianReal a v) ≠ ∞ := ne_top_of_le_ne_top htop (le_max_left _ _)
  have hb : klDiv ξ (gaussianReal b v) ≠ ∞ := ne_top_of_le_ne_top htop (le_max_right _ _)
  -- A finite relative entropy with respect to a Gaussian law gives a finite first moment.
  have hexp : Integrable (fun x : ℝ ↦ rexp |x|) (gaussianReal a v) := by
    simpa using integrable_exp_mul_abs (X := id) (t := 1)
      (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))
  have hξ : Integrable id ξ := (integrable_norm_iff (by fun_prop)).1
    (integrable_of_integrable_exp_of_klDiv_ne_top (ae_of_all _ fun x ↦ abs_nonneg x) hexp ha)
  rw [ENNReal.ofReal_le_iff_le_toReal htop, ENNReal.toReal_max ha hb]
  -- Average the two lower bounds, for the slopes `c` and `-c`.
  set c : ℝ := (b - a) / (2 * v)
  have h₁ := (ENNReal.ofReal_le_iff_le_toReal ha).1
    (hξ.ofReal_mul_integral_sub_le_klDiv_gaussianReal a v c)
  have h₂ := (ENNReal.ofReal_le_iff_le_toReal hb).1
    (hξ.ofReal_mul_integral_sub_le_klDiv_gaussianReal b v (-c))
  have hc : (a - b) ^ 2 / (8 * v) = ((b - a) * c - v * c ^ 2) / 2 := by
    simp only [c]
    field_simp
    ring
  linarith [le_max_left (klDiv ξ (gaussianReal a v)).toReal (klDiv ξ (gaussianReal b v)).toReal,
    le_max_right (klDiv ξ (gaussianReal a v)).toReal (klDiv ξ (gaussianReal b v)).toReal]

/-- **Relative entropy between isotropic Gaussian laws.** On `EuclideanSpace ℝ ι`, for variances
`u, v > 0`, `klDiv N(a, u • 1) N(b, v • 1)` is
`card ι / 2 * (u / v - 1 - log (u / v)) + ‖a - b‖ ^ 2 / (2 v)`. -/
theorem klDiv_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℝ ι) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    klDiv (multivariateGaussian a (u • 1)) (multivariateGaussian b (v • 1)) =
      ENNReal.ofReal
        (Fintype.card ι / 2 * (u / v - 1 - log (u / v)) + ‖a - b‖ ^ 2 / (2 * v)) := by
  lift u to ℝ≥0 using hu.le
  lift v to ℝ≥0 using hv.le
  have hu0 : u ≠ 0 := by exact_mod_cast hu.ne'
  have hv0 : v ≠ 0 := by exact_mod_cast hv.ne'
  -- Each coordinate term is nonnegative, by `log x ≤ x - 1`.
  have hlog : 0 ≤ (u : ℝ) / v - 1 - log ((u : ℝ) / v) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < u / v by positivity)]
  rw [Probability.multivariateGaussian_smul_one_eq_map_pi,
    Probability.multivariateGaussian_smul_one_eq_map_pi, ← MeasurableEquiv.coe_toLp,
    Measure.klDiv_map_measurableEquiv, klDiv_pi]
  simp_rw [Real.klDiv_gaussianReal_gaussianReal _ _ hu0 hv0]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, Finset.sum_add_distrib,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  simp only [PiLp.sub_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

/-- The relative entropy between isotropic Gaussian laws on Euclidean space with a common
positive variance `v` is `‖a - b‖ ^ 2 / (2 v)`. -/
theorem klDiv_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    klDiv (multivariateGaussian a (v • 1)) (multivariateGaussian b (v • 1)) =
      ENNReal.ofReal (‖a - b‖ ^ 2 / (2 * v)) := by
  simpa [hv.ne'] using klDiv_multivariateGaussian_smul_one a b hv hv

/-- The relative entropy between two laws of the Gaussian location experiment on Euclidean space
with a common scale `σ ≠ 0` is `‖a - b‖ ^ 2 / (2 σ ^ 2)`. -/
theorem klDiv_gaussianLocationKernel {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : σ ≠ 0)
    (a b : EuclideanSpace ℝ ι) :
    klDiv (gaussianLocationKernel (EuclideanSpace ℝ ι) σ a)
        (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b) =
      ENNReal.ofReal (‖a - b‖ ^ 2 / (2 * σ ^ 2)) := by
  classical
  rw [gaussianLocationKernel_eq_multivariateGaussian,
    gaussianLocationKernel_eq_multivariateGaussian, klDiv_multivariateGaussian a b (by positivity)]

/-- **The log-likelihood ratio between isotropic Gaussian laws of a common variance.** For a
variance `v > 0`, the log-likelihood ratio of `N(b, v • 1)` against `N(a, v • 1)` is
`x ↦ (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 v)`, almost everywhere. -/
theorem llr_multivariateGaussian_ae_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    llr (multivariateGaussian b (v • 1)) (multivariateGaussian a (v • 1))
      =ᵐ[multivariateGaussian b (v • 1)] fun x ↦ (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 * v) := by
  have hS : (v • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hb := Probability.multivariateGaussian_absolutelyContinuous hS b
  have hdens (m : EuclideanSpace ℝ ι) : llr (multivariateGaussian m (v • 1)) volume =ᵐ[volume]
      fun x ↦ log (Probability.multivariateGaussianPDFReal m (v • 1) x) := by
    filter_upwards [Probability.rnDeriv_multivariateGaussian hS m] with x hx
    simp [llr_def, hx]
  -- The two densities share their normalising constant, so the difference of their logarithms
  -- is the difference of the exponents.
  have hlog (x : EuclideanSpace ℝ ι) :
      log (Probability.multivariateGaussianPDFReal b (v • 1) x) -
        log (Probability.multivariateGaussianPDFReal a (v • 1) x) =
        (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 * v) := by
    simp only [Probability.multivariateGaussianPDFReal_smul, inv_one, Matrix.det_one, mul_one]
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_exp]
    simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, real_inner_self_eq_norm_sq]
    field_simp
    ring
  filter_upwards [llr_add_llr
      (Probability.multivariateGaussian_absolutelyContinuous_multivariateGaussian hS hS b a) hb,
    hb.ae_le (hdens a), hb.ae_le (hdens b)] with x hx hxa hxb
  rw [Pi.add_apply, hxa, hxb] at hx
  linarith [hlog x]

/-- **Moving the centre of an isotropic Gaussian reference.** Let `ν` be a probability measure on
Euclidean space with a first moment and mean `b = ∫ y ∂ν`. For every point `a` and every variance
`v > 0`, `klDiv ν N(a, v • 1) = klDiv ν N(b, v • 1) + ‖a - b‖ ^ 2 / (2 v)`. In particular no
isotropic Gaussian reference of variance `v` is closer to `ν` than `N(b, v • 1)`. -/
theorem klDiv_multivariateGaussian_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (a : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    klDiv ν (multivariateGaussian a (v • 1)) =
      klDiv ν (multivariateGaussian (∫ y, y ∂ν) (v • 1)) +
        ENNReal.ofReal (‖a - ∫ y, y ∂ν‖ ^ 2 / (2 * v)) := by
  set b := ∫ y, y ∂ν
  have hS : (v • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hac := Probability.multivariateGaussian_absolutelyContinuous_multivariateGaussian hS hS
  by_cases hνb : ν ≪ multivariateGaussian b (v • 1)
  swap
  · -- Otherwise `ν` is not absolutely continuous with respect to either (mutually absolutely
    -- continuous) reference, so both sides are infinite.
    rw [klDiv_of_not_ac hνb, klDiv_of_not_ac fun h ↦ hνb (h.trans (hac a b)), top_add]
  -- The log-likelihood ratio `x ↦ (‖x - a‖² - ‖x - b‖²) / (2 v)` is affine,
  -- `⟪x - b, b - a⟫ / v + ‖a - b‖² / (2 v)`, so against every law `ρ` with a first moment and
  -- mean `b` it is integrable with integral `‖a - b‖² / (2 v)`.
  have hmean (ρ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ρ] (hρ : Integrable id ρ)
      (hρb : ∫ y, y ∂ρ = b) :
      Integrable (fun x ↦ (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 * v)) ρ ∧
        ∫ x, (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 * v) ∂ρ = ‖a - b‖ ^ 2 / (2 * v) := by
    have heq : (fun x ↦ (‖x - a‖ ^ 2 - ‖x - b‖ ^ 2) / (2 * v)) =
        fun x ↦ ⟪x - b, b - a⟫ / v + ‖a - b‖ ^ 2 / (2 * v) := by
      ext x
      rw [show x - a = (x - b) + (b - a) by abel, norm_add_sq_real, norm_sub_rev a b]
      field_simp
      ring
    have hsub : Integrable (fun x ↦ x - b) ρ := hρ.sub (integrable_const b)
    have hlin : Integrable (fun x ↦ ⟪x - b, b - a⟫) ρ := hsub.inner_const _
    refine heq ▸ ⟨(hlin.div_const v).add (integrable_const _), ?_⟩
    rw [integral_add (hlin.div_const v) (integrable_const _), integral_div]
    simp_rw [real_inner_comm (b - a)]
    rw [integral_inner hsub, integral_sub (f := fun x ↦ x) hρ (integrable_const b), hρb]
    simp
  have hllr := llr_multivariateGaussian_ae_eq a b hv
  obtain ⟨hintν, hν'⟩ := hmean ν hν rfl
  obtain ⟨hintb, hb'⟩ := hmean _ IsGaussian.integrable_id integral_id_multivariateGaussian
  -- Csiszár's identity splits off `klDiv N(b, v • 1) N(a, v • 1) = ‖a - b‖² / (2 v)`.
  rw [klDiv_eq_klDiv_add_klDiv hνb (hac b a) ((integrable_congr (hνb.ae_le hllr)).2 hintν)
    ((integrable_congr hllr).2 hintb)
    (by rw [integral_congr_ae (hνb.ae_le hllr), integral_congr_ae hllr, hν', hb']),
    klDiv_multivariateGaussian b a hv, norm_sub_rev]

/-- In positive dimension, the relative entropy of a Gaussian law with positive definite
covariance with respect to a point mass is infinite. The point mass `dirac b` is the Gaussian law
`multivariateGaussian b 0` with zero covariance. -/
theorem klDiv_multivariateGaussian_dirac {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (multivariateGaussian a S) (Measure.dirac b) = ∞ := by
  refine klDiv_of_not_ac fun h ↦ ?_
  have hcompl : multivariateGaussian a S {b}ᶜ = 0 :=
    h (by simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl])
  rw [prob_compl_eq_one_sub (measurableSet_singleton b),
    Probability.multivariateGaussian_absolutelyContinuous hS a (measure_singleton b),
    tsub_zero] at hcompl
  exact one_ne_zero hcompl

/-- In positive dimension, the relative entropy of a point mass with respect to a Gaussian law
with positive definite covariance is infinite. -/
theorem klDiv_dirac_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    klDiv (Measure.dirac a) (multivariateGaussian b S) = ∞ := by
  refine klDiv_of_not_ac fun h ↦ ?_
  have ha := h <|
    Probability.multivariateGaussian_absolutelyContinuous hS b (measure_singleton a)
  simp at ha

/-- For a nonzero variance `v`, the relative entropy between two Gaussian sequence laws
`⊗ⱼ N(θⱼ, v)` and `⊗ⱼ N(θ'ⱼ, v)` whose means differ in finitely many coordinates is
`∑ⱼ (θⱼ - θ'ⱼ) ^ 2 / (2 v)`. -/
theorem klDiv_infinitePi_gaussianReal_of_variance_ne_zero {ι : Type*} (θ θ' : ι → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hθ : (Function.support (θ - θ')).Finite) :
    klDiv (Measure.infinitePi fun j ↦ gaussianReal (θ j) v)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) v) =
      ENNReal.ofReal ((∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (2 * v)) := by
  rw [klDiv_infinitePi, tsum_eq_sum (s := hθ.toFinset) fun j hj ↦ ?_]
  · simp_rw [Real.klDiv_gaussianReal _ _ hv]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, Finset.sum_div]
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, Pi.sub_apply, ne_eq,
      not_not, sub_eq_zero] at hj
    rw [hj, klDiv_self]

/-- For `ε ≠ 0`, the relative entropy between two Gaussian sequence laws `⊗ⱼ N(θⱼ, ε²)` and
`⊗ⱼ N(θ'ⱼ, ε²)` whose means differ in finitely many coordinates is
`∑ⱼ (θⱼ - θ'ⱼ) ^ 2 / (2 ε ^ 2)`. (For `ε = 0` and `θ ≠ θ'` the laws are distinct Dirac masses
and the divergence is infinite.) This is
`TauCeti.klDiv_infinitePi_gaussianReal_of_variance_ne_zero` at the variance `ε ^ 2`. -/
theorem klDiv_infinitePi_gaussianReal {ι : Type*} (θ θ' : ι → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hθ : (Function.support (θ - θ')).Finite) :
    klDiv (Measure.infinitePi fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) (ε ^ 2).toNNReal) =
      ENNReal.ofReal ((∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (2 * ε ^ 2)) := by
  rw [klDiv_infinitePi_gaussianReal_of_variance_ne_zero θ θ' (by simp [hε]) hθ,
    Real.coe_toNNReal _ (sq_nonneg ε)]

end TauCeti
