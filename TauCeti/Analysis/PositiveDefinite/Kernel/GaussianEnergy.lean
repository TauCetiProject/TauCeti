/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Gaussian kernel energies of finite measures

Let `E` be a finite-dimensional real inner product space and `c ≥ 0`. The Gaussian kernel
`exp (-c ‖x - y‖²)` is the characteristic function of the standard Gaussian measure `γ` on `E` at
`√(2c) • (x - y)`. Integrating it against `μ ⊗ ν` for finite measures `μ` and `ν` and applying
Fubini's theorem gives the Gaussian average of `φ_μ(√(2c) • ξ) · conj φ_ν(√(2c) • ξ)`, where `φ_μ`
and `φ_ν` are the characteristic functions. Consequently the Gaussian kernel energy of `μ - ν`,
the double integral of the kernel against `(μ - ν) ⊗ (μ - ν)`, is the Gaussian average of
`‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖²`, and in particular it is nonnegative. For `c > 0` it vanishes
only when `μ = ν`, since the standard Gaussian has full support and characteristic functions are
continuous and determine finite measures. These identities are the strict positive-definiteness
input of the Gaussian superposition arguments for the logarithmic kernel and the power kernels
`‖x - y‖ ^ α` on `E`.

## Main results

* `TauCeti.integrable_exp_neg_mul_sq_norm_sub`: the Gaussian kernel is integrable against a
  finite measure on `E × E`.
* `TauCeti.integral_exp_neg_mul_sq_norm_sub_prod`: the Gaussian kernel integrated against
  `μ ⊗ ν` as a Gaussian average of `φ_μ · conj φ_ν`.
* `TauCeti.integral_norm_charFun_sub_sq_stdGaussian`: the Gaussian kernel energy of `μ - ν` as a
  Gaussian average of `‖φ_μ - φ_ν‖²`.
* `TauCeti.eq_of_integral_norm_charFun_sub_sq_stdGaussian_eq_zero`: a vanishing Gaussian kernel
  energy of `μ - ν` forces `μ = ν`.
* `MeasureTheory.integral_exp_neg_mul_sq_sub_prod` and
  `MeasureTheory.integral_norm_charFun_sub_sq_gaussianReal`: the same identities on `ℝ`, averaged
  against `gaussianReal 0 (2 s)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate NNReal

namespace TauCeti

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c ≥ 0`, is bounded by `1`, hence integrable against
a finite measure. -/
theorem integrable_exp_neg_mul_sq_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (ρ : Measure (E × E))
    [IsFiniteMeasure ρ] {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : E × E ↦ Real.exp (-(c * ‖z.1 - z.2‖ ^ 2))) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c ≥ 0`, integrated against `μ ⊗ ν` is the average
of `φ_μ · conj φ_ν` at `√(2c) • ξ` against the standard Gaussian measure, since the kernel is the
characteristic function of the standard Gaussian at `√(2c) • (x - y)`. -/
theorem integral_exp_neg_mul_sq_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) :
    ((∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ ξ, charFun μ (√(2 * c) • ξ) * conj (charFun ν (√(2 * c) • ξ)) ∂stdGaussian E := by
  set r := √(2 * c)
  let e : (E × E) → E → ℂ := fun z ξ ↦
    cexp (inner ℝ z.1 (r • ξ) * I) * cexp (inner ℝ z.2 (-(r • ξ)) * I)
  have hpt (z : E × E) :
      (Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) : ℂ) = ∫ ξ, e z ξ ∂stdGaussian E := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← charFun_stdGaussian_sqrt_smul hc (z.1 - z.2),
      charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [e, ← Complex.exp_add]
    congr 1
    rw [inner_smul_right, inner_sub_right, inner_neg_right, inner_smul_right, inner_smul_right,
      real_inner_comm ξ z.1, real_inner_comm ξ z.2]
    push_cast
    ring
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod (stdGaussian E)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p ↦ ?_)
    simp [e, Function.uncurry, Complex.norm_exp]
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [e]
  rw [integral_prod_mul (fun x : E ↦ cexp (inner ℝ x (r • ξ) * I))
    (fun y : E ↦ cexp (inner ℝ y (-(r • ξ)) * I)), ← charFun_apply, ← charFun_apply, charFun_neg]

/-- **Gaussian kernel energy of a difference of measures.** For finite measures `μ` and `ν` on
`E` and `c ≥ 0`, the double integral of `exp (-c ‖x - y‖²)` against `(μ - ν) ⊗ (μ - ν)` is the
average of `‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖²` against the standard Gaussian measure. In
particular it is nonnegative. -/
theorem integral_norm_charFun_sub_sq_stdGaussian [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) :
    ∫ ξ, ‖charFun μ (√(2 * c) • ξ) - charFun ν (√(2 * c) • ξ)‖ ^ 2 ∂stdGaussian E =
      (∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := by
  set r := √(2 * c)
  have hswap : ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod μ =
      ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν :=
    integral_prod_swap_comp_sub (f := fun t ↦ Real.exp (-(c * ‖t‖ ^ 2)))
      (fun t ↦ by simp only [norm_neg]) μ ν
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hpt (ξ : E) : ((‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2 : ℝ) : ℂ) =
      charFun μ (r • ξ) * conj (charFun μ (r • ξ)) + charFun ν (r • ξ) * conj (charFun ν (r • ξ)) -
        (charFun μ (r • ξ) * conj (charFun ν (r • ξ)) +
          charFun ν (r • ξ) * conj (charFun μ (r • ξ))) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  simp_rw [hpt]
  have h (α β : Measure E) : Integrable (fun ξ ↦ charFun α (r • ξ) * conj (charFun β (r • ξ)))
      (stdGaussian E) :=
    (integrable_charFun_mul_conj_charFun α β _).comp_measurable (measurable_const_smul r)
  rw [integral_sub, integral_add (h μ μ) (h ν ν), integral_add (h μ ν) (h ν μ),
    ← integral_exp_neg_mul_sq_norm_sub_prod hc, ← integral_exp_neg_mul_sq_norm_sub_prod hc,
    ← integral_exp_neg_mul_sq_norm_sub_prod hc, ← integral_exp_neg_mul_sq_norm_sub_prod hc, hswap]
  · push_cast
    ring
  · exact (h μ μ).add (h ν ν)
  · exact (h μ ν).add (h ν μ)

/-- **A vanishing Gaussian kernel energy forces equal measures.** For finite measures `μ` and `ν`
on `E` and `c > 0`, if the average of `‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖²` against the standard
Gaussian measure vanishes, then `μ = ν`. -/
theorem eq_of_integral_norm_charFun_sub_sq_stdGaussian_eq_zero [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c)
    (h : ∫ ξ, ‖charFun μ (√(2 * c) • ξ) - charFun ν (√(2 * c) • ξ)‖ ^ 2 ∂stdGaussian E = 0) :
    μ = ν := by
  set r := √(2 * c)
  have hr : r ≠ 0 := by positivity
  have hcont : Continuous fun ξ : E ↦ charFun μ (r • ξ) - charFun ν (r • ξ) :=
    (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r)).sub
      (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r))
  have hint : Integrable (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) (stdGaussian E) :=
    (integrable_norm_charFun_sub_sq μ ν _).comp_measurable (measurable_const_smul r)
  have hae : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg _) hint).1 h
  -- The standard Gaussian has full support, so the continuous integrand vanishes everywhere.
  have hall : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq (stdGaussian E) (hcont.norm.pow 2) continuous_const).1 hae
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun hall (r⁻¹ • t)
  simpa [smul_inv_smul₀ hr, sub_eq_zero] using ht

end TauCeti

namespace MeasureTheory

variable {μ ν : Measure ℝ}

/-- The pushforward of the standard Gaussian measure on `ℝ` under `t ↦ √(2s) t` is
`gaussianReal 0 (2 s)`: the case `c = √(2s)` of
`TauCeti.Probability.map_const_mul_stdGaussian_real`. -/
private theorem map_sqrt_smul_stdGaussian (s : ℝ≥0) :
    (stdGaussian ℝ).map (fun t : ℝ ↦ √(2 * (s : ℝ)) • t) = gaussianReal 0 (2 * s) := by
  simp_rw [smul_eq_mul, TauCeti.Probability.map_const_mul_stdGaussian_real]
  congr 1
  ext
  push_cast
  exact Real.sq_sqrt (by positivity)

/-- The Gaussian kernel `exp (-s (x - y)²)` integrated against `μ ⊗ ν` is the Gaussian average
of `φ_μ · conj φ_ν`, since the kernel is the characteristic function of `gaussianReal 0 (2 s)` at
`x - y`. This is `TauCeti.integral_exp_neg_mul_sq_norm_sub_prod` on `ℝ`. -/
theorem integral_exp_neg_mul_sq_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ≥0) :
    ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ t, charFun μ t * conj (charFun ν t) ∂gaussianReal 0 (2 * s) := by
  rw [← map_sqrt_smul_stdGaussian, integral_map (by fun_prop)
    (TauCeti.integrable_charFun_mul_conj_charFun μ ν _).aestronglyMeasurable]
  refine Eq.trans ?_ (TauCeti.integral_exp_neg_mul_sq_norm_sub_prod (E := ℝ) s.coe_nonneg)
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Gaussian kernel energy of a difference of measures.** For finite measures `μ` and `ν` on
`ℝ`, the double integral of `exp (-s (x - y)²)` against `(μ - ν) ⊗ (μ - ν)` is the average of
`‖φ_μ - φ_ν‖²` against `gaussianReal 0 (2 s)`. In particular it is nonnegative. This is
`TauCeti.integral_norm_charFun_sub_sq_stdGaussian` on `ℝ`. -/
theorem integral_norm_charFun_sub_sq_gaussianReal [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s) =
      (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν := by
  rw [← map_sqrt_smul_stdGaussian, integral_map (by fun_prop)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν _).aestronglyMeasurable]
  refine (TauCeti.integral_norm_charFun_sub_sq_stdGaussian (E := ℝ) s.coe_nonneg).trans ?_
  simp only [Real.norm_eq_abs, sq_abs]

end MeasureTheory
