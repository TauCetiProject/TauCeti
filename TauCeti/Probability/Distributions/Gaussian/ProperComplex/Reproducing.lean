/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product

/-!
# Reproducing formula for standard complex Gaussian vectors

Let `w` be a random vector with independent standard complex Gaussian coordinates `w i`, `i ∈ ι`.
Its law is `Measure.pi fun _ ↦ properComplexGaussianScalar`, with density
`π^(-N) exp (-∑ i, ‖w i‖²)`, where `N = Fintype.card ι`. If `F` is an entire function on `ι → ℂ`
such that `F(√2 w)` is integrable, then for every `z`

`E[F(w) exp (∑ i, conj (w i) * z i)] = F(z)`.

This is the Bargmann–Fock reproducing formula `TauCeti.integral_mul_cexp_reproducing`, whose
hypothesis is that `F(w) exp (-|w|² / 2)` be integrable for Lebesgue measure. The substitution
`w ↦ √2 w` turns this into integrability of `F(√2 w)` for the Gaussian law. That form is convenient
when the law of a statistic of `w` is known. It holds for every measurable `F` with
`‖F w‖ ≤ K exp (C ‖w‖)`.

## Main results

* `TauCeti.Probability.integral_mul_cexp_pi_properComplexGaussianScalar`: the reproducing formula.
* `TauCeti.Probability.integrable_comp_sqrt_two_smul_pi_properComplexGaussianScalar_iff` and
  `TauCeti.Probability.integrable_exp_smul_pi_properComplexGaussianScalar_iff`: equivalent forms of
  its integrability hypothesis.
* `TauCeti.Probability.integrable_pi_properComplexGaussianScalar_of_norm_le`: measurable functions
  of at most exponential growth are integrable.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
-/

public section

open Complex MeasureTheory TauCeti.MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The law of independent standard complex Gaussian coordinates, as a density. -/
private theorem pi_properComplexGaussianScalar_eq_withDensity :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) = volume.withDensity
      fun w ↦ ENNReal.ofReal (Real.exp (-∑ i, ‖w i‖ ^ 2) / Real.pi ^ Fintype.card ι) := by
  classical
  rw [← properComplexGaussianMeasure_zero_one_eq_pi,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
  congr 1
  ext w
  simp [properComplexGaussianPDF_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability for the Gaussian law, in terms of Lebesgue measure. -/
private theorem integrable_pi_properComplexGaussianScalar_iff {F : (ι → ℂ) → E} :
    Integrable F (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) ↔
      Integrable fun w ↦ Real.exp (-∑ i, ‖w i‖ ^ 2) • F w := by
  rw [pi_properComplexGaussianScalar_eq_withDensity, integrable_withDensity_ofReal_iff
    (Continuous.aemeasurable (by fun_prop)) (.of_forall fun w ↦ by positivity)]
  simp_rw [div_eq_inv_mul, mul_smul]
  exact integrable_smul_iff (by positivity) _

/-- For a vector `w` of independent standard complex Gaussian variables, `F(√2 w)` is integrable if
and only if `exp (-|w|² / 2) F(w)` is integrable for Lebesgue measure. -/
theorem integrable_comp_sqrt_two_smul_pi_properComplexGaussianScalar_iff {F : (ι → ℂ) → E} :
    Integrable (fun w ↦ F (√2 • w)) (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) ↔
      Integrable fun w ↦ Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2) • F w := by
  rw [integrable_pi_properComplexGaussianScalar_iff,
    ← integrable_comp_smul_iff volume (fun w ↦ Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2) • F w)
      (R := √2) (by positivity)]
  have h (w : ι → ℂ) : -(∑ i, ‖(√2 • w) i‖ ^ 2) / 2 = -∑ i, ‖w i‖ ^ 2 := by
    simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
    ring
  simp_rw [h]

/-- For a vector `w` of independent standard complex Gaussian variables, `exp (|w|² / 2) F(w)` is
integrable if and only if `F(√2 w)` is. -/
theorem integrable_exp_smul_pi_properComplexGaussianScalar_iff {F : (ι → ℂ) → E} :
    Integrable (fun w ↦ Real.exp ((∑ i, ‖w i‖ ^ 2) / 2) • F w)
        (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) ↔
      Integrable (fun w ↦ F (√2 • w)) (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) := by
  rw [integrable_comp_sqrt_two_smul_pi_properComplexGaussianScalar_iff,
    integrable_pi_properComplexGaussianScalar_iff]
  simp_rw [smul_smul, ← Real.exp_add]
  refine integrable_congr (.of_forall fun w ↦ ?_)
  beta_reduce
  congr 2
  ring

/-- For a vector `w` of independent standard complex Gaussian variables, `exp (C ‖w‖)` is
integrable for every `C`. -/
private theorem integrable_exp_mul_norm_pi_properComplexGaussianScalar (C : ℝ) :
    Integrable (fun w ↦ Real.exp (C * ‖w‖))
      (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) := by
  rw [integrable_pi_properComplexGaussianScalar_iff]
  refine (Fock.integrable_measure_iff.1 (Fock.integrable_exp_mul_norm_gaussian C)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun w ↦ ?_)
  have hsum : 0 ≤ ∑ i, ‖w i‖ ^ 2 := by positivity
  rw [Fock.norm_gaussian, smul_eq_mul, Real.norm_of_nonneg (by positivity), ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  linarith

omit [NormedSpace ℝ E] in
/-- An almost everywhere strongly measurable function of at most exponential growth is integrable
for the law of independent standard complex Gaussian variables. -/
theorem integrable_pi_properComplexGaussianScalar_of_norm_le {F : (ι → ℂ) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : ι ↦ properComplexGaussianScalar)) {K C : ℝ}
    (hle : ∀ w, ‖F w‖ ≤ K * Real.exp (C * ‖w‖)) :
    Integrable F (Measure.pi fun _ : ι ↦ properComplexGaussianScalar) :=
  ((integrable_exp_mul_norm_pi_properComplexGaussianScalar C).const_mul K).mono' hF
    (.of_forall hle)

/-- **Reproducing formula.** Let `w` be a vector of independent standard complex Gaussian variables
and let `F` be an entire function such that `F(√2 w)` is integrable. Then
`E[F(w) exp (∑ i, conj (w i) * z i)] = F(z)` for every `z`. -/
theorem integral_mul_cexp_pi_properComplexGaussianScalar {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (hi : Integrable (fun w ↦ F (√2 • w)) (Measure.pi fun _ : ι ↦ properComplexGaussianScalar))
    (z : ι → ℂ) :
    ∫ w, F w * exp (∑ i, conj (w i) * z i) ∂(Measure.pi fun _ : ι ↦ properComplexGaussianScalar) =
      F z := by
  rw [integrable_comp_sqrt_two_smul_pi_properComplexGaussianScalar_iff] at hi
  have h1 : Integrable fun w ↦ ‖F w‖ * Real.exp (-(∑ i, ‖w i‖ ^ 2) / 2) := by
    simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm] using hi.norm
  rw [← integral_mul_cexp_reproducing hF h1 z, integral_smul_measure,
    pi_properComplexGaussianScalar_eq_withDensity, integral_withDensity_ofReal
      (Continuous.aemeasurable (by fun_prop)) (.of_forall fun w ↦ by positivity),
    ENNReal.toReal_ofReal (by positivity), ← integral_smul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [real_smul]
  push_cast
  ring

end TauCeti.Probability
