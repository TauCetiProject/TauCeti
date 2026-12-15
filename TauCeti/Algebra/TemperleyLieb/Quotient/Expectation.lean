/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Positivity
public import TauCeti.Algebra.TemperleyLieb.Trace.Expectation

/-!
# Trace expectation in the positive Jones quotient tower

For the normalized Markov trace at an admissible loop parameter, expectation onto
the image of the preceding stage closes the last strand, scales by `δ⁻¹` and
includes the result back into the larger quotient.
-/

public section

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ} {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr)

/-- The trace expectation onto the preceding positive Jones quotient applies
`quotientExpectation` (last-strand closure scaled by `δ⁻¹`) and reincludes the result. -/
@[simp]
theorem traceExpectation_range_quotientStrandIncl (hδ : δ ∈ jonesLoopParameters)
    (n : ℕ) (x : htr.Quotient (n + 1)) :
    (htr.quotientStrandIncl n).range.traceExpectation
        (htr.normalizedQuotientTrace hδ (n + 1)).toLinearMap x =
      htr.quotientStrandIncl n (htr.quotientExpectation n x) := by
  rw [toLinearMap_normalizedQuotientTrace,
    htr.traceExpectation_range_quotientStrandIncl_of_ne_zero
      (isUnit_of_mem_jonesLoopParameters hδ).ne_zero]

end TauCeti.TemperleyLieb.IsMarkovTrace
