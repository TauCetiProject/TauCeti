/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Poisson integrals in logarithmic boundary coordinates

The exponential map `z ↦ exp (π * I * z)` sends the vertical strip to the upper half-plane.
Its two boundary lines are parametrized by `exp (-π * t)` and `-exp (-π * t)`.
Splitting a Poisson integral at zero and using these two parameters expresses harmonic measure
as two integrals over the whole real line. The point zero and the omitted point of the Cayley
coordinate are null, so no limits at the two ends of the strip are required.

The formula `circleAverage_log_affine_inverseCayleyCoord_eq_boundary_integrals` performs both
changes of variables and reads the two traces as `f (t * I)` and `f (1 + t * I)`. The accompanying
integrability theorem permits subsequent applications of dominated convergence. The formulas use
the half-plane kernel, so they also apply before simplifying the two densities to strip kernels.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, §4.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Lemmas C.2.9–C.2.10.
-/

public section

open Complex MeasureTheory Set
open Real (circleAverage)
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability of Poisson data transfers to both logarithmically parametrized boundary
lines. No boundedness or endpoint limits of the data are required. -/
theorem integrable_upperHalfPlanePoissonKernel_exp_smul {h : ℝ → E} {z : ℂ}
    (hh : Integrable (fun x ↦ upperHalfPlanePoissonKernel z x • h x)) :
    Integrable (fun t ↦ (π * Real.exp (-π * t) *
      upperHalfPlanePoissonKernel z (Real.exp (-π * t))) • h (Real.exp (-π * t))) ∧
    Integrable (fun t ↦ (π * Real.exp (-π * t) *
      upperHalfPlanePoissonKernel z (-Real.exp (-π * t))) • h (-Real.exp (-π * t))) := by
  have hsub (g : ℝ → E) (hg : IntegrableOn g (Ioi 0)) :
      Integrable (fun t ↦ (π * Real.exp (-π * t)) • g (Real.exp (-π * t))) := by
    have he := (integrable_comp_exp g).2 hg
    simpa only [Pi.smul_def, smul_smul] using
      (he.comp_mul_left' (neg_ne_zero.mpr Real.pi_ne_zero)).smul π
  exact ⟨by simpa only [smul_smul, mul_assoc] using hsub _ hh.integrableOn,
    by simpa only [smul_smul, mul_assoc] using hsub _ hh.comp_neg.integrableOn⟩

/-- Splitting a Poisson integral over the positive and negative half-lines, with logarithmic
parameters on both, gives the two boundary integrals of the vertical strip. -/
theorem integral_upperHalfPlanePoissonKernel_smul_eq_exp_integrals {h : ℝ → E} {z : ℂ}
    (hh : Integrable (fun x ↦ upperHalfPlanePoissonKernel z x • h x)) :
    (∫ x, upperHalfPlanePoissonKernel z x • h x) =
      (∫ t, (π * Real.exp (-π * t) *
        upperHalfPlanePoissonKernel z (Real.exp (-π * t))) • h (Real.exp (-π * t))) +
      ∫ t, (π * Real.exp (-π * t) *
        upperHalfPlanePoissonKernel z (-Real.exp (-π * t))) • h (-Real.exp (-π * t)) := by
  have hsub (g : ℝ → E) :
      (∫ t, (π * Real.exp (-π * t)) • g (Real.exp (-π * t))) = ∫ x in Ioi 0, g x := by
    simp_rw [mul_smul]
    rw [integral_smul, Measure.integral_comp_mul_left
      (fun x ↦ Real.exp x • g (Real.exp x)) (-π), integral_comp_exp, smul_smul]
    simp [abs_of_pos Real.pi_pos, Real.pi_ne_zero]
  simp_rw [mul_smul] at hsub ⊢
  rw [hsub (fun x ↦ upperHalfPlanePoissonKernel z x • h x),
    hsub (fun x ↦ upperHalfPlanePoissonKernel z (-x) • h (-x)),
    integral_comp_neg_Ioi 0 (fun x ↦ upperHalfPlanePoissonKernel z x • h x),
    neg_zero, add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hh.integrableOn hh.integrableOn).symm

/-- **Circle averages as vertical-strip boundary integrals.** The logarithm of the affine
inverse Cayley coordinate, divided by `π * I`, reads the two boundary traces as `f (t * I)`
and `f (1 + t * I)`. No value or limit of `f` at either end of the strip is prescribed. -/
theorem circleAverage_log_affine_inverseCayleyCoord_eq_boundary_integrals (f : ℂ → E)
    {z : ℂ} (hz : 0 < z.im)
    (hf : CircleIntegrable
      (fun w ↦ f (Complex.log ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ) / (π * I))) 0 1) :
    circleAverage
      (fun w ↦ f (Complex.log ((z.re + z.im * inverseCayleyCoord w : ℝ) : ℂ) / (π * I))) 0 1 =
      (∫ t, (π * Real.exp (-π * t) *
        upperHalfPlanePoissonKernel z (Real.exp (-π * t))) • f (t * I)) +
      ∫ t, (π * Real.exp (-π * t) *
        upperHalfPlanePoissonKernel z (-Real.exp (-π * t))) • f (1 + t * I) := by
  have hpos (t : ℝ) :
      Complex.log (Real.exp (-π * t) : ℂ) / (π * I) = t * I := by
    rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    field_simp
    simp [I_sq]
  have hneg (t : ℝ) :
      Complex.log (-(Real.exp (-π * t) : ℂ)) / (π * I) = 1 + t * I := by
    have hl := Complex.log_ofReal_mul (Real.exp_pos (-π * t)) (x := (-1 : ℂ))
      (neg_ne_zero.mpr one_ne_zero)
    simp only [mul_neg_one, Real.log_exp, Complex.log_neg_one] at hl
    rw [hl]
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
  rw [circleAverage_comp_affine_inverseCayleyCoord
    (fun x ↦ f (Complex.log (x : ℂ) / (π * I))) hz]
  simpa only [Complex.ofReal_neg, hpos, hneg] using
    integral_upperHalfPlanePoissonKernel_smul_eq_exp_integrals
    ((circleIntegrable_comp_affine_inverseCayleyCoord_iff
      (h := fun x ↦ f (Complex.log (x : ℂ) / (π * I))) hz).1 hf)

end TauCeti
