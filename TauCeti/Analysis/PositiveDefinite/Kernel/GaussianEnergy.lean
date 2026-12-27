/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.CharFun.Energy
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Prod.Swap

/-!
# Gaussian kernel energies of finite measures

Let `E` be a finite-dimensional real inner product space and `c ≥ 0`. The Gaussian kernel
`exp (-c ‖x - y‖²)` is the characteristic function of the standard Gaussian measure `γ` on `E` at
`√(2c) • (x - y)`. Integrating it against `μ ⊗ ν` for finite measures `μ` and `ν` and applying
Fubini's theorem gives the Gaussian average of `φ_μ(√(2c) • ξ) · conj φ_ν(√(2c) • ξ)`, where `φ_μ`
and `φ_ν` are the characteristic functions. Consequently the Gaussian kernel energy of `μ - ν`,
the double integral of the kernel against `(μ - ν) ⊗ (μ - ν)`, is the Gaussian average of
`‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖²`, and in particular it is nonnegative. These identities are
the positive-definiteness input of the Gaussian superposition arguments for the logarithmic kernel
on `ℝ` and the power kernels `‖x - y‖ ^ α` on `E`.

## Main results

* `TauCeti.integrable_exp_neg_mul_sq_norm_sub`: the Gaussian kernel is integrable against a
  finite measure on `E × E`.
* `TauCeti.integral_exp_neg_mul_sq_norm_sub_prod`: the Gaussian kernel integrated against
  `μ ⊗ ν` as a Gaussian average of `φ_μ · conj φ_ν`.
* `TauCeti.integral_norm_charFun_sub_sq_stdGaussian`: the Gaussian kernel energy of `μ - ν` as a
  Gaussian average of `‖φ_μ - φ_ν‖²`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate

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
  have h := integral_charFun_sub_prod μ ν ((stdGaussian E).map (√(2 * c) • ·))
  rw [integral_map (by fun_prop) (integrable_charFun_mul_conj_charFun μ ν _).aestronglyMeasurable]
    at h
  rw [← h, ← integral_complex_ofReal]
  simp only [charFun_map_smul, charFun_stdGaussian_sqrt_smul hc, ofReal_exp, ofReal_neg]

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
  have hswap : ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod μ =
      ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν :=
    integral_prod_swap_comp_sub (f := fun t ↦ Real.exp (-(c * ‖t‖ ^ 2)))
      (fun t ↦ by simp only [norm_neg]) μ ν
  have h := integral_norm_charFun_sub_sq μ ν ((stdGaussian E).map (√(2 * c) • ·))
  rw [integral_map (by fun_prop) (integrable_norm_charFun_sub_sq μ ν _).aestronglyMeasurable] at h
  simp only [charFun_map_smul, charFun_stdGaussian_sqrt_smul hc, ← ofReal_neg, ← ofReal_exp,
    integral_complex_ofReal, hswap] at h
  rw [← Complex.ofReal_inj, h]
  push_cast
  ring

end TauCeti
