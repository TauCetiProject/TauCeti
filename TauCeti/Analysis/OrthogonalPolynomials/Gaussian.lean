/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# The Gaussian orthogonality measure

A real Gaussian measure of nonzero variance, the orthogonality measure of the Hermite polynomials,
is an orthogonality measure in the sense of
`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure`. It is kept apart from the basic theory so
that the general orthogonal-polynomial files do not depend on Gaussian probability theory.

For the standard Gaussian measure the monic orthogonal polynomials are the probabilists' Hermite
polynomials `He_n` (Mathlib's `Polynomial.hermite`), with squared norms `h_n = n!`, so the
recurrence coefficients are `α_n = 0` and `β_n = n`, and the monic recurrence is
`He_{n+2} = x He_{n+1} - (n + 1) He_n`.

## Main results

* `isOrthogonalityMeasure_gaussianReal`: a nondegenerate Gaussian is an orthogonality measure.
* `monic_gaussianReal`: the monic orthogonal polynomials of the standard Gaussian are `He_n`.
* `normSq_monic_gaussianReal`: their squared norms are `h_n = n!`.
* `alpha_gaussianReal`, `beta_gaussianReal`: the recurrence coefficients are `α_n = 0` and
  `β_n = n`.

## References

* *NIST Digital Library of Mathematical Functions*, §18.3.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

/-- A Gaussian measure of nonzero variance, the orthogonality measure of the Hermite polynomials,
is an orthogonality measure. -/
theorem isOrthogonalityMeasure_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    IsOrthogonalityMeasure (gaussianReal m v) where
  integrable_pow n := TauCeti.integrable_pow_gaussianReal m v n
  support_infinite := by
    simpa [TauCeti.Probability.support_gaussianReal, hv] using Set.infinite_univ

/-- The probabilists' Hermite polynomials `He_n`, mapped to `ℝ[X]`, are an orthogonal system for
the standard Gaussian measure. -/
theorem isOrthogonal_map_hermite_gaussianReal :
    IsOrthogonal (gaussianReal 0 1) fun n => (hermite n).map (Int.castRingHom ℝ) where
  natDegree_eq n := by rw [(hermite_monic n).natDegree_map, natDegree_hermite]
  ne_zero n := ((hermite_monic n).map _).ne_zero
  pairing_eq_zero m n hmn := by
    simp only [pairing_def, ← algebraMap_int_eq, eval_map_algebraMap]
    rw [integral_hermite_mul_hermite_gaussianReal, ite_eq_right hmn]

/-- **The Hermite polynomials as monic orthogonal polynomials.** The monic orthogonal polynomials
of the standard Gaussian measure are the probabilists' Hermite polynomials `He_n`. -/
theorem monic_gaussianReal (n : ℕ) :
    monic (gaussianReal 0 1) n = (hermite n).map (Int.castRingHom ℝ) := by
  have hμ := isOrthogonalityMeasure_gaussianReal 0 one_ne_zero
  rw [isOrthogonal_map_hermite_gaussianReal.eq_C_leadingCoeff_mul_monic hμ.integrable_pow
    (hμ.natCast_le_encard_support n), ((hermite_monic n).map _).leadingCoeff, C_1, one_mul]

/-- The squared norms of the monic orthogonal polynomials of the standard Gaussian measure are
`h_n = ∫ He_n² dγ = n!`. -/
theorem normSq_monic_gaussianReal (n : ℕ) :
    normSq (gaussianReal 0 1) (monic (gaussianReal 0 1)) n = n.factorial := by
  simp only [normSq_def, monic_gaussianReal, pairing_def, ← algebraMap_int_eq,
    eval_map_algebraMap]
  rw [integral_hermite_mul_hermite_gaussianReal, ite_eq_left rfl]

/-- The recurrence coefficient `β_n` of the standard Gaussian measure is `n`. -/
theorem beta_gaussianReal (n : ℕ) : beta (gaussianReal 0 1) n = n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [beta_succ, normSq_monic_gaussianReal, normSq_monic_gaussianReal, Nat.factorial_succ,
      Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- The recurrence coefficient `α_n` of the standard Gaussian measure is `0`: the coefficient of
`x^{n-1}` in `He_n` vanishes by parity. -/
theorem alpha_gaussianReal (n : ℕ) : alpha (gaussianReal 0 1) n = 0 := by
  have hμ := isOrthogonalityMeasure_gaussianReal 0 one_ne_zero
  have hp := isOrthogonal_monic hμ.integrable_pow
  -- the next coefficient of `He_{m+1}` is its coefficient of `x^m`, which vanishes by parity
  have hnext (m : ℕ) : (monic (gaussianReal 0 1) (m + 1)).nextCoeff = 0 := by
    rw [hp.nextCoeff_succ, monic_gaussianReal, coeff_map,
      coeff_hermite_of_odd_add ⟨m, by ring⟩, map_zero]
  rw [← recB_monic, recB_eq_coeff hμ.integrable_pow hp (by simp), hnext]
  cases n with
  | zero => rw [hp.nextCoeff_zero, zero_div, zero_div, sub_zero]
  | succ n => rw [hnext, zero_div, zero_div, sub_zero]

end TauCeti.OrthogonalPolynomials
