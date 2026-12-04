/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# The Gaussian orthogonality measure

A real Gaussian measure of nonzero variance, the orthogonality measure of the Hermite polynomials,
is an orthogonality measure in the sense of
`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure`. It is kept apart from the basic theory so
that the general orthogonal-polynomial files do not depend on Gaussian probability theory.

## Main results

* `isOrthogonalityMeasure_gaussianReal`: a nondegenerate Gaussian is an orthogonality measure.

## References

* *NIST Digital Library of Mathematical Functions*, §18.3.
-/

public section

open ProbabilityTheory

namespace TauCeti.OrthogonalPolynomials

/-- A Gaussian measure of nonzero variance, the orthogonality measure of the Hermite polynomials,
is an orthogonality measure. -/
theorem isOrthogonalityMeasure_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    IsOrthogonalityMeasure (gaussianReal m v) where
  integrable_pow n := TauCeti.integrable_pow_gaussianReal m v n
  support_infinite := by
    simpa [TauCeti.Probability.support_gaussianReal, hv] using Set.infinite_univ

end TauCeti.OrthogonalPolynomials
