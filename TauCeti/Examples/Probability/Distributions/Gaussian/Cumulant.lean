/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Moments.Tilted.Cumulant

/-!
# Checks for the third and fourth cumulants of a real Gaussian

By `TauCeti.iteratedDeriv_four_cgf_zero`, the fourth derivative at zero of the
cumulant-generating function of a real Gaussian law `N(m, v)` is its fourth central moment `3 v²`
minus three times its squared variance `v²`, which is zero, although the fourth central moment
itself is positive when `v ≠ 0`. The third derivative at zero is the third central moment, which
vanishes by symmetry. Both agree with the explicit cumulant-generating function
`t ↦ m t + v t² / 2`, a polynomial of degree two.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.GaussianCumulant

/-- The fourth cumulant of a nondegenerate real Gaussian vanishes, although its fourth central
moment `3 v²` is positive. -/
example (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    iteratedDeriv 4 (cgf id (gaussianReal m v)) 0 = 0 ∧
      0 < centralMoment id 4 (gaussianReal m v) := by
  have h4 : centralMoment id 4 (gaussianReal m v) = 3 * (v : ℝ) ^ 2 := by
    simpa [mul_comm] using centralMoment_id_two_mul_gaussianReal m v 2
  rw [iteratedDeriv_four_cgf_zero (by simp), h4, variance_id_gaussianReal]
  exact ⟨by ring, by positivity⟩

/-- The third cumulant of a real Gaussian vanishes. -/
example (m : ℝ) (v : ℝ≥0) : iteratedDeriv 3 (cgf id (gaussianReal m v)) 0 = 0 := by
  rw [iteratedDeriv_three_cgf_zero (by simp)]
  simpa using centralMoment_id_two_mul_add_one_gaussianReal m v 1

/-- The fourth derivative of the explicit Gaussian cumulant-generating function vanishes
identically, in agreement with the computation through central moments. -/
example (m : ℝ) (v : ℝ≥0) (t : ℝ) : iteratedDeriv 4 (cgf id (gaussianReal m v)) t = 0 := by
  have h : cgf id (gaussianReal m v) = fun u ↦ m * u + v * u ^ 2 / 2 := by
    ext u
    simp [cgf, mgf_id_gaussianReal]
  have h' : deriv (fun u : ℝ ↦ m * u + v * u ^ 2 / 2) = fun u ↦ m + v * u := by
    ext u
    exact (((hasDerivAt_id u).const_mul m).add
      (((hasDerivAt_pow 2 u).const_mul (v : ℝ)).div_const 2)).deriv.trans (by simp; ring)
  simp [h, h', iteratedDeriv_succ]

end TauCeti.Examples.GaussianCumulant
