/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Moment- and cumulant-generating functions of Gaussian linear functionals

This file proves that every almost everywhere measurable continuous linear functional of a
Gaussian measure has finite exponential moments of every real order and computes its
moment-generating function. It then specializes the general result to inner products against a
multivariate Gaussian vector, expressing the variance as the covariance-matrix quadratic form,
and computes the corresponding cumulant-generating function. It also computes the
moment-generating function of a linear combination of independent real Gaussian variables, in
particular of a linear form `y ⬝ᵥ g` of a vector `g` with independent Gaussian coordinates; this
is the auxiliary Gaussian integral in the decoupling proof of the Hanson–Wright inequality.
Since the moment-generating function determines the law, such a linear form is itself a real
Gaussian variable.

The general results require no norm on the source space. Almost everywhere measurability of
the functional suffices; the default proof handles continuous functionals when open sets are
measurable, including sigma algebras larger than the Borel sigma algebra.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integrable_exp_mul_gaussianReal` states that every real
  exponential moment of a real Gaussian random variable is integrable.
* `ProbabilityTheory.HasGaussianLaw.integrableExpSet_gaussianReal` identifies its exact
  exponential-integrability domain with all of `ℝ`.
* `ProbabilityTheory.HasGaussianLaw.integral_exp`: `E[exp X] = exp (E X + Var X / 2)`.
* `ProbabilityTheory.HasGaussianLaw.memLp_exp`: `exp X` lies in `Lᵖ` for every `p < ∞`.
* `ProbabilityTheory.HasGaussianLaw.integral_abs_mul_exp_le`:
  `E[|X| exp Y] ≤ √(E X²) exp (E Y + Var Y)` for `X` in `L²` and Gaussian `Y`.
* `ProbabilityTheory.IsGaussian.integrableExpSet_dual` identifies the exponential-integrability
  domain of an almost everywhere measurable continuous linear functional of a Gaussian measure
  with all of `ℝ`.
* `ProbabilityTheory.IsGaussian.mgf_dual` computes the moment-generating function of an almost
  everywhere measurable continuous linear functional of a Gaussian measure from its mean and
  variance.
* `ProbabilityTheory.IsGaussian.lintegral_ofReal_exp_mul_dual` gives the same exponential
  moment as a nonnegative integral.
* `ProbabilityTheory.HasGaussianLaw.eLpNorm_exp_mul` computes the `Lᵖ` norm of the exponential
  of a real Gaussian random variable, and `ProbabilityTheory.IsGaussian.eLpNorm_exp_mul_dual`
  specializes it to a continuous linear functional of a Gaussian measure.
* `TauCeti.Probability.integral_exp_mul_inner_stdGaussian` and
  `TauCeti.Probability.eLpNorm_exp_mul_inner_stdGaussian` specialize these to a linear function
  under the standard Gaussian.
* `TauCeti.Probability.integrableExpSet_inner_multivariateGaussian` gives the exact domain for a
  directional
  functional of a multivariate Gaussian.
* `TauCeti.Probability.map_inner_multivariateGaussian` identifies scalar linear projections.
* `ProbabilityTheory.HasLaw.inner_multivariateGaussian_toEuclideanLin` gives the corresponding
  `HasLaw` statement for an inner-product projection of a multivariate Gaussian random vector.
* `TauCeti.Probability.mgf_inner_multivariateGaussian` gives the corresponding closed formula.
* `TauCeti.Probability.cgf_inner_multivariateGaussian` gives its real logarithm, the quadratic
  polynomial determined by the directional mean and variance.
* `ProbabilityTheory.iIndepFun.mgf_sum_mul_gaussianReal` computes the moment-generating function
  of `∑ i ∈ s, y i * X i` for independent real Gaussian variables `X i`, and
  `TauCeti.Probability.mgf_dotProduct_pi_gaussianReal` specializes it to a linear form under a
  finite product of real Gaussian laws.
* `TauCeti.Probability.map_dotProduct_pi_gaussianReal` identifies the law of that linear form as
  the real Gaussian law with the corresponding mean and variance. For standard coordinates,
  `TauCeti.Probability.map_sum_mul_pi_gaussianReal` writes it as the standard real Gaussian law
  scaled by the Euclidean norm of the coefficients.
* `TauCeti.Probability.integrable_exp_mul_sum_mul_gaussianReal` says that such a linear
  combination has finite exponential moments of every order, even without independence, and
  `TauCeti.Probability.memLp_exp_sum_mul_gaussianReal` that its exponential lies in `Lᵖ` for every
  finite `p`.
* `TauCeti.Probability.integral_exp_int_mul_sin_gaussianReal` shows that the sine at frequency
  `2π` is orthogonal to every integer-exponent exponential under the standard Gaussian law.
* `TauCeti.Probability.integral_cos_gaussianReal` computes the cosine transform of a real Gaussian
  law.
* `TauCeti.Probability.integral_mul_exp_mul_gaussianReal` and
  `integrable_mul_exp_mul_gaussianReal` give the first exponentially tilted moment of a real
  Gaussian law and its integrability.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, IMS Lecture Notes--Monograph
  Series 53.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

namespace HasGaussianLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The exact exponential-integrability domain of a real Gaussian random variable is all of the
real line. -/
@[simp]
theorem integrableExpSet_gaussianReal (hX : HasGaussianLaw X P) :
    integrableExpSet X P = Set.univ :=
  hX.hasLaw_gaussianReal.integrableExpSet_eq.trans
    integrableExpSet_id_gaussianReal

/-- Every real exponential moment of a real Gaussian random variable is integrable. -/
theorem integrable_exp_mul_gaussianReal (hX : HasGaussianLaw X P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  exact integrable_of_mem_integrableExpSet (by simp [hX.integrableExpSet_gaussianReal])

/-- The `Lᵖ` norm of the exponential of a real Gaussian random variable, for `0 < p < ∞`:
`‖exp (c X)‖_p = exp (c P[X] + p c² / 2 · Var[X; P])`. -/
theorem eLpNorm_exp_mul (hX : HasGaussianLaw X P) (c : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) :
    eLpNorm (fun ω ↦ Real.exp (c * X ω)) p P =
      .ofReal (Real.exp (c * P[X] + p.toReal * c ^ 2 / 2 * Var[X; P])) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpow (ω : Ω) :
      ‖Real.exp (c * X ω)‖ₑ ^ p.toReal = .ofReal (Real.exp (p.toReal * c * X ω)) := by
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr.le, ← Real.exp_mul]
    ring_nf
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (c * X ω)) P :=
    (Real.measurable_exp.comp_aemeasurable (hX.aemeasurable.const_mul c)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm]
  simp_rw [hpow]
  rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul_gaussianReal _)
      (.of_forall fun _ ↦ (Real.exp_pos _).le), ← mgf, mgf_gaussianReal hX.hasLaw_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  congr 2
  field_simp

end HasGaussianLaw

namespace IsGaussian

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  [MeasurableSpace E] {μ : Measure E} [IsGaussian μ]

/-- An almost everywhere measurable continuous linear functional of a Gaussian measure has finite
exponential moments of every real order. -/
theorem integrableExpSet_dual (L : StrongDual ℝ E) (hL : AEMeasurable L μ := by fun_prop) :
    integrableExpSet L μ = Set.univ :=
  (HasLaw.mk hL (IsGaussian.map_eq_gaussianReal L)).hasGaussianLaw.integrableExpSet_gaussianReal

/-- The moment-generating function of an almost everywhere measurable continuous linear functional
of a Gaussian measure is determined by its mean and variance. -/
theorem mgf_dual (L : StrongDual ℝ E) (t : ℝ) (hL : AEMeasurable L μ := by fun_prop) :
    mgf L μ t = Real.exp (t * μ[L] + t ^ 2 / 2 * Var[L; μ]) := by
  rw [← mgf_id_map hL, IsGaussian.map_eq_gaussianReal L, mgf_id_gaussianReal]
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  ring_nf

/-- The exponential moment of an almost everywhere measurable continuous linear functional of a
Gaussian measure as a nonnegative integral:
`∫⁻ exp (t L) dμ = exp (t μ[L] + t² / 2 · Var[L; μ])`. -/
theorem lintegral_ofReal_exp_mul_dual (L : StrongDual ℝ E) (t : ℝ)
    (hL : AEMeasurable L μ := by fun_prop) :
    ∫⁻ y, .ofReal (Real.exp (t * L y)) ∂μ =
      .ofReal (Real.exp (t * μ[L] + t ^ 2 / 2 * Var[L; μ])) := by
  have hint : t ∈ integrableExpSet L μ := by simp [integrableExpSet_dual L hL]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← mgf_dual L t hL, mgf]

/-- The `Lᵖ` norm of the exponential of an almost everywhere measurable continuous linear
functional of a Gaussian measure, for `0 < p < ∞`:
`‖exp (c L)‖_p = exp (c μ[L] + p c² / 2 · Var[L; μ])`. -/
theorem eLpNorm_exp_mul_dual (L : StrongDual ℝ E) (c : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hL : AEMeasurable L μ := by fun_prop) :
    eLpNorm (fun y ↦ Real.exp (c * L y)) p μ =
      .ofReal (Real.exp (c * μ[L] + p.toReal * c ^ 2 / 2 * Var[L; μ])) :=
  (HasLaw.mk hL (IsGaussian.map_eq_gaussianReal L)).hasGaussianLaw.eLpNorm_exp_mul c hp0 hp

end IsGaussian

namespace iIndepFun

variable {Ω γ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : γ → Ω → ℝ}
  {μ : γ → ℝ} {v : γ → ℝ≥0}

/-- The moment-generating function of a linear combination `∑ i ∈ s, y i * X i` of independent
real Gaussian variables `X i ∼ N(μ i, v i)` is that of the Gaussian law with mean
`∑ i ∈ s, y i * μ i` and variance `∑ i ∈ s, v i * y i ^ 2`. Only the variables indexed by `s`
need be independent and Gaussian. -/
theorem mgf_sum_mul_gaussianReal {s : Finset γ} (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (y : γ → ℝ) (r : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, y i * X i ω) P r =
      Real.exp (r * ∑ i ∈ s, y i * μ i + r ^ 2 / 2 * ∑ i ∈ s, (v i : ℝ) * y i ^ 2) := by
  -- The scaled variables are still independent, so the mgf factors over the summands.
  have h := (hInd.comp (fun i x ↦ y i * x) fun i ↦ measurable_const_mul (y i)).mgf_sum₀
    (fun i ↦ (hLaw i i.property).aemeasurable.const_mul (y i)) Finset.univ (t := r)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum,
    ← Finset.prod_coe_sort s]
  convert h using 1
  · congr 1
    ext ω
    simp [Function.comp_def, Finset.restrict, Finset.sum_attach s fun i ↦ y i * X i ω]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Function.comp_def, mgf_const_mul, Finset.restrict, mgf_gaussianReal (hLaw i i.property)]
  ring_nf

end iIndepFun

end ProbabilityTheory

open ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The first exponentially tilted moment of a real Gaussian law:
`∫ x exp (t x) ∂N(μ, v) = (μ + v t) exp (μ t + v t² / 2)`, the derivative of its
moment-generating function. -/
theorem integral_mul_exp_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x, x * Real.exp (t * x) ∂gaussianReal μ v =
      (μ + v * t) * Real.exp (μ * t + v * t ^ 2 / 2) := by
  have ht : t ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal μ v)) := by simp
  -- The tilted moment is the derivative at `t` of the moment-generating function.
  rw [← deriv_mgf ht, mgf_fun_id_gaussianReal]
  have hd : HasDerivAt (fun s : ℝ => μ * s + v * s ^ 2 / 2) (μ + v * t) t := by
    convert ((hasDerivAt_id' t).const_mul μ).add
      (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2) using 1
    ring
  rw [hd.exp.deriv, mul_comm]

/-- The first exponentially tilted moment of a real Gaussian law is integrable. -/
theorem integrable_mul_exp_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ => x * Real.exp (t * x)) (gaussianReal μ v) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun x : ℝ => x) (μ := gaussianReal μ v) (by simp) 1

/-- A linear combination `∑ i ∈ s, y i * X i` of real Gaussian variables `X i` has finite
exponential moments of every real order `r`: the function `ω ↦ exp (r * ∑ i ∈ s, y i * X i ω)` is
integrable. The variables need not be independent, and only those indexed by `s` need be Gaussian.
The measure need be finite only for the empty sum, whose integrand is the constant `1`; otherwise
the law of any summand makes it a probability measure. -/
theorem integrable_exp_mul_sum_mul_gaussianReal {Ω γ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : γ → Ω → ℝ} {μ : γ → ℝ} {v : γ → ℝ≥0}
    (s : Finset γ) (hfinite : s = ∅ → IsFiniteMeasure P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (y : γ → ℝ) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * ∑ i ∈ s, y i * X i ω)) P := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have := hfinite rfl
    simp
  -- Hölder's inequality with every exponent equal to the number of summands.
  have hcard : (0 : ℝ) < s.card := mod_cast hs.card_pos
  refine integrable_exp_mul_sum_of_integrable_exp_mul (p := fun _ ↦ (s.card : ℝ))
    (fun _ _ ↦ hcard) (by simp [hcard.ne']) fun i hi ↦ ?_
  simpa only [mul_assoc] using
    (hLaw i hi).hasGaussianLaw.integrable_exp_mul_gaussianReal (s.card * r * y i)

/-- The exponential of a linear combination `∑ i ∈ s, y i * X i` of real Gaussian variables `X i`
lies in `Lᵖ` for every finite `p`. The variables need not be independent or jointly Gaussian, and
only those indexed by `s` need be Gaussian. As in `integrable_exp_mul_sum_mul_gaussianReal`, the
measure need be finite only for the empty sum. -/
theorem memLp_exp_sum_mul_gaussianReal {Ω γ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : γ → Ω → ℝ} {μ : γ → ℝ} {v : γ → ℝ≥0}
    (s : Finset γ) (hfinite : s = ∅ → IsFiniteMeasure P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (y : γ → ℝ) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    MemLp (fun ω ↦ Real.exp (∑ i ∈ s, y i * X i ω)) p P := by
  have : IsFiniteMeasure P := by
    rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
    · exact hfinite hs
    · have := (hLaw i hi).isProbabilityMeasure
      infer_instance
  have hq : 0 < p.toReal + 1 := by positivity
  refine ((memLp_exp_iff_integrable_exp_mul hq).2
    (integrable_exp_mul_sum_mul_gaussianReal s hfinite hLaw y _)).mono_exponent ?_
  exact (ENNReal.le_ofReal_iff_toReal_le hp hq.le).2 (by linarith)

/-- The moment-generating function of a linear form `g ↦ y ⬝ᵥ g` under a finite product of
real Gaussian laws `gaussianReal (μ l) (v l)`, that is, for a vector of independent Gaussian
coordinates. -/
theorem mgf_dotProduct_pi_gaussianReal {γ : Type*} [Fintype γ] (y μ : γ → ℝ) (v : γ → ℝ≥0)
    (r : ℝ) :
    mgf (fun g : γ → ℝ ↦ y ⬝ᵥ g) (Measure.pi fun l ↦ gaussianReal (μ l) (v l)) r =
      Real.exp (r * (y ⬝ᵥ μ) + r ^ 2 / 2 * ∑ l, (v l : ℝ) * y l ^ 2) := by
  -- The coordinate projections are independent, with the factor laws as their laws.
  have hInd : iIndepFun (fun l (g : γ → ℝ) ↦ g l) (Measure.pi fun l ↦ gaussianReal (μ l) (v l)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  simpa only [dotProduct] using (hInd.restrict Finset.univ).mgf_sum_mul_gaussianReal
    (fun l _ ↦ (measurePreserving_eval (fun l ↦ gaussianReal (μ l) (v l)) l).hasLaw) y r

/-- The law of a linear form `g ↦ y ⬝ᵥ g` under a finite product of real Gaussian laws
`gaussianReal (μ l) (v l)`: a linear combination of independent Gaussian coordinates is Gaussian,
with mean `y ⬝ᵥ μ` and variance `∑ l, v l * y l ^ 2`. -/
theorem map_dotProduct_pi_gaussianReal {γ : Type*} [Fintype γ] (y μ : γ → ℝ) (v : γ → ℝ≥0) :
    (Measure.pi fun l ↦ gaussianReal (μ l) (v l)).map (fun g ↦ y ⬝ᵥ g) =
      gaussianReal (y ⬝ᵥ μ) (∑ l, v l * ‖y l‖₊ ^ 2) := by
  -- Both laws have the same moment-generating function, finite on all of `ℝ`.
  refine (TauCeti.Measure.ext_of_mgf (by simp) (Filter.Eventually.of_forall fun r ↦ ?_)).symm
  rw [mgf_id_map (by fun_prop), mgf_dotProduct_pi_gaussianReal, mgf_id_gaussianReal]
  push_cast
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

/-- A real linear combination of independent standard real Gaussian coordinates is a standard real
Gaussian scaled by the Euclidean norm `√(∑ i, ‖a i‖ ^ 2)` of the coefficients. -/
theorem map_sum_mul_pi_gaussianReal {γ : Type*} [Fintype γ] (a : γ → ℝ) :
    (Measure.pi fun _ : γ ↦ gaussianReal 0 1).map (fun z ↦ ∑ i, a i * z i) =
      (gaussianReal 0 1).map (fun z ↦ √(∑ i, ‖a i‖ ^ 2) * z) := by
  have hsum : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := map_dotProduct_pi_gaussianReal a (fun _ ↦ 0) fun _ ↦ 1
  simp only [dotProduct] at h
  rw [h, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hsum]

/-- The sine at frequency `2π` is orthogonal under the standard Gaussian law to every
exponential with an integer exponent. -/
theorem integral_exp_int_mul_sin_gaussianReal (n : ℤ) :
    ∫ y, Real.exp ((n : ℝ) * y) * Real.sin (2 * Real.pi * y) ∂gaussianReal 0 1 = 0 := by
  -- The integrand is the imaginary part of `exp (z * y)` for `z = n + 2πi`.
  let z : ℂ := (n : ℝ) + (2 * Real.pi : ℝ) * Complex.I
  have hzint : Integrable (fun y : ℝ => Complex.exp (z * y)) (gaussianReal 0 1) :=
    integrable_cexp_mul_of_re_mem_integrableExpSet measurable_id.aemeasurable (by simp [z])
  calc
    _ = ∫ y, (Complex.exp (z * y)).im ∂gaussianReal 0 1 := by
      congr with y
      simp [Complex.exp_im, z]
    _ = (∫ y, Complex.exp (z * y) ∂gaussianReal 0 1).im := by
      simpa only [RCLike.im_to_complex] using integral_im hzint
    _ = (Complex.exp (z ^ 2 / 2)).im := by
      simpa [complexMGF] using
        congrArg Complex.im (complexMGF_id_gaussianReal (μ := 0) (v := 1) z)
    _ = 0 := by
      have him : (z ^ 2 / 2).im = n * (2 * Real.pi) := by
        simp [z, pow_two]
        ring
      rw [Complex.exp_im, him, Real.sin_periodic.int_mul_eq, Real.sin_zero, mul_zero]

/-- The cosine transform of the Gaussian law `gaussianReal μ v` is `exp (-v t² / 2) cos (t μ)`,
the real part of its characteristic function. -/
theorem integral_cos_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ y, Real.cos (t * y) ∂gaussianReal μ v =
      Real.exp (-(v * t ^ 2) / 2) * Real.cos (t * μ) := by
  rw [TauCeti.integral_cos_mul_eq_re_charFun, charFun_gaussianReal, Complex.exp_re]
  simp [← Complex.ofReal_pow, neg_div]

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The moment-generating function of a linear function under the standard Gaussian:
`∫ exp (c ⟪v, y⟫) dγ(y) = exp (c² ‖v‖² / 2)`. -/
theorem integral_exp_mul_inner_stdGaussian (v : E) (c : ℝ) :
    ∫ y, Real.exp (c * ⟪v, y⟫) ∂stdGaussian E = Real.exp (c ^ 2 * ‖v‖ ^ 2 / 2) := by
  have h := IsGaussian.mgf_dual (μ := stdGaussian E) (innerSL ℝ v) c
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  simp only [mgf, innerSL_apply_apply] at h
  rw [h]
  ring_nf

/-- The `Lᵖ` norm under the standard Gaussian of the exponential of a linear function, for
`0 < p < ∞`: `‖exp (c ⟪v, ·⟫)‖_p = exp (p c² ‖v‖² / 2)`. -/
theorem eLpNorm_exp_mul_inner_stdGaussian (v : E) (c : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) :
    eLpNorm (fun y ↦ Real.exp (c * ⟪v, y⟫)) p (stdGaussian E) =
      .ofReal (Real.exp (p.toReal * c ^ 2 * ‖v‖ ^ 2 / 2)) := by
  have h := IsGaussian.eLpNorm_exp_mul_dual (μ := stdGaussian E) (innerSL ℝ v) c hp0 hp
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  simp only [innerSL_apply_apply] at h
  rw [h]
  ring_nf

end StdGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every directional linear functional of a multivariate Gaussian has finite exponential moments
of all real orders.

This remains true for a covariance matrix that is not positive semidefinite: Mathlib then
totalizes the multivariate Gaussian to a Dirac measure at its mean. -/
theorem integrableExpSet_inner_multivariateGaussian (m θ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    integrableExpSet (fun x ↦ ⟪θ, x⟫) (multivariateGaussian m S) = Set.univ := by
  simpa only [coe_innerSL_apply] using
    IsGaussian.integrableExpSet_dual (μ := multivariateGaussian m S) (innerSL ℝ θ)

/-- A real linear projection of a multivariate Gaussian has the corresponding directional mean
and covariance quadratic form as its scalar Gaussian parameters. -/
@[simp]
theorem map_inner_multivariateGaussian (m q : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun x ↦ ⟪q, x⟫) =
      gaussianReal ⟪q, m⟫ (⟪q, S.toEuclideanLin q⟫).toNNReal := by
  have hmean : (∫ x, ⟪q, x⟫ ∂multivariateGaussian m S) = ⟪q, m⟫ := by
    simpa using (innerSL ℝ q).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian m S))
  have hvar : Var[fun x ↦ ⟪q, x⟫; multivariateGaussian m S] =
      ⟪q, S.toEuclideanLin q⟫ := by
    rw [← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    exact (Matrix.inner_toEuclideanCLM S q q).symm
  simpa only [coe_innerSL_apply, hmean, hvar] using
    (IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian m S) (innerSL ℝ q))

/-- The moment-generating function of the inner product against a multivariate Gaussian vector.

The exponent consists of the directional mean and one half of the covariance quadratic form,
scaled respectively by `t` and `t²`. -/
theorem mgf_inner_multivariateGaussian (m θ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : ℝ) :
    mgf (fun x ↦ ⟪θ, x⟫) (multivariateGaussian m S) t =
      Real.exp (t * ⟪θ, m⟫ + t ^ 2 / 2 * ⟪θ, S.toEuclideanLin θ⟫) := by
  have hnonneg : 0 ≤ ⟪θ, S.toEuclideanLin θ⟫ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.mulVecLin_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg θ.ofLp
  rw [← mgf_id_map (by fun_prop), map_inner_multivariateGaussian m θ hS,
    mgf_id_gaussianReal, Real.coe_toNNReal _ hnonneg]
  ring_nf

/-- The cumulant-generating function of an inner product against a multivariate Gaussian vector
is the quadratic polynomial determined by its directional mean and variance.

The formula holds for every real order, including for singular positive-semidefinite covariance
matrices. -/
@[simp]
theorem cgf_inner_multivariateGaussian (m θ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : ℝ) :
    cgf (fun x ↦ ⟪θ, x⟫) (multivariateGaussian m S) t =
      t * ⟪θ, m⟫ + t ^ 2 / 2 * ⟪θ, S.toEuclideanLin θ⟫ := by
  rw [cgf, mgf_inner_multivariateGaussian m θ hS t, Real.log_exp]

end TauCeti.Probability

namespace ProbabilityTheory

/-- A directional inner-product projection of a multivariate Gaussian random vector has the
corresponding scalar Gaussian law. -/
theorem HasLaw.inner_multivariateGaussian_toEuclideanLin {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (q : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪q, X ω⟫) (gaussianReal ⟪q, m⟫ (⟪q, S.toEuclideanLin q⟫).toNNReal) P :=
  (HasLaw.mk (by fun_prop) (TauCeti.Probability.map_inner_multivariateGaussian m q hS)).fun_comp hX

namespace HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- The exponential moment of a real Gaussian variable: `E[exp X] = Real.exp (E X + Var X / 2)`. -/
theorem integral_exp (hX : HasGaussianLaw X P) :
    ∫ ω, Real.exp (X ω) ∂P = Real.exp (P[X] + Var[X; P] / 2) := by
  have h := mgf_gaussianReal hX.hasLaw_gaussianReal 1
  simpa [mgf, Real.coe_toNNReal _ (variance_nonneg X P)] using h

/-- The exponential of a real Gaussian variable lies in `Lᵖ` for every `p < ∞`. -/
theorem memLp_exp (hX : HasGaussianLaw X P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ Real.exp (X ω)) p P := by
  simpa using TauCeti.Probability.memLp_exp_sum_mul_gaussianReal {()} (by simp)
    (fun _ _ ↦ hX.hasLaw_gaussianReal) (fun _ ↦ 1) hp

/-- If `Y` is a real Gaussian variable and `X` is square-integrable, then
`E[|X| exp Y] ≤ √(E X²) exp (E Y + Var Y)`. The variables need not be jointly Gaussian. -/
theorem integral_abs_mul_exp_le (hY : HasGaussianLaw Y P) (hX : MemLp X 2 P) :
    ∫ ω, |X ω| * Real.exp (Y ω) ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) * Real.exp (P[Y] + Var[Y; P]) := by
  have h2Y : HasGaussianLaw (fun ω ↦ 2 * Y ω) P := by
    simpa using hY.map_fun ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hsq : ∫ ω, Real.exp (Y ω) ^ 2 ∂P = Real.exp (P[Y] + Var[Y; P]) ^ 2 := by
    simp_rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    rw [h2Y.integral_exp, integral_const_mul, variance_const_mul]
    ring_nf
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hX.abs
    (hY.memLp_exp ENNReal.ofNat_ne_top)
  simpa only [Pi.abs_apply, sq_abs, hsq, mul_pow,
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (X ω))] using h

end HasGaussianLaw

end ProbabilityTheory
