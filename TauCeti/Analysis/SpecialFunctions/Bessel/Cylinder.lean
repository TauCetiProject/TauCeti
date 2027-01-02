/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Real
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# Real cylinder functions

The real combinations of Bessel functions of the first and second kinds solve
Bessel's equation on the positive half-line.
-/

public section

open Filter

namespace Real

variable {x : ℝ}

/-- The first derivative of a real cylinder function on the positive half-line. -/
private theorem hasDerivAt_cylinder_of_deriv (ν α β : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re)
      (α * deriv (besselJ ν) x + β * (deriv (Complex.besselY ν) x).re) x :=
  ((hasDerivAt_besselJ ν hx.ne').differentiableAt.hasDerivAt.const_mul α).add
    ((Complex.analyticOnNhd_besselY ν x
      (Complex.ofReal_mem_slitPlane.2 hx)).differentiableAt.hasDerivAt.real_of_complex.const_mul β)

/-- For real `ν`, `α`, `β` the function `y = α J_ν + β Y_ν` is differentiable on `(0, ∞)`. -/
theorem differentiableAt_cylinder (ν α β : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) x :=
  (hasDerivAt_cylinder_of_deriv ν α β hx).differentiableAt

/-- For real `ν`, `α`, `β` the function `y = α J_ν + β Y_ν` solves Bessel's equation
`y'' = (ν²/x² - 1) y - y'/x` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_cylinder (ν α β : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re)
      ((ν ^ 2 / x ^ 2 - 1) * (α * besselJ ν x + β * (Complex.besselY ν x).re) -
        deriv (fun t : ℝ ↦ α * besselJ ν t + β * (Complex.besselY ν t).re) x / x) x := by
  have hz {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 ht
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hode : deriv (deriv (Complex.besselY ν)) x = ((ν ^ 2 / x ^ 2 - 1 : ℝ) : ℂ) *
      Complex.besselY ν x - deriv (Complex.besselY ν) x / x := by
    have h := Complex.bessel_ode_div_sq hx₀ (Complex.besselY_ode ν (hz hx))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h
    push_cast
    linear_combination h
  have hY' := (Complex.analyticOnNhd_besselY ν x
    (hz hx)).deriv.differentiableAt.hasDerivAt.real_of_complex
  rw [hode, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re] at hY'
  refine ((((hasDerivAt_deriv_besselJ ν hx.ne').const_mul α).add
    (hY'.const_mul β)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [(hasDerivAt_cylinder_of_deriv ν α β hx).deriv]
    ring
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact (hasDerivAt_cylinder_of_deriv ν α β ht).deriv

end Real
