/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.ChiSquaredDivergence.Basic
import TauCeti.InformationTheory.RenyiDivergence.Gaussian

/-!
# The chi-squared divergence between Gaussian laws

For normal laws with a common nonzero variance `v`,
`1 + chiSqDiv (gaussianReal a v) (gaussianReal b v) = exp ((a - b)² / v)`. This is the Hellinger
integral of order `2`, computed in `TauCeti.hellingerIntegral_gaussianReal`.

## Main results

* `TauCeti.one_add_chiSqDiv_gaussianReal`: `1 + χ²(N(a, v), N(b, v)) = exp ((a - b)² / v)`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Section 2.4.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The chi-squared divergence between the normal laws `N(a, v)` and `N(b, v)` with a common
nonzero variance `v`: `1 + χ² = exp ((a - b)² / v)`. -/
theorem one_add_chiSqDiv_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    1 + chiSqDiv (gaussianReal a v) (gaussianReal b v) =
      ENNReal.ofReal (Real.exp ((a - b) ^ 2 / v)) := by
  rw [one_add_chiSqDiv_eq_hellingerIntegral, hellingerIntegral_gaussianReal _ _ _ hv]
  congr 2
  field_simp
  ring

end TauCeti
