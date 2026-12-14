/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Positivity
public import TauCeti.Algebra.TemperleyLieb.Trace.CommutingSquare

/-!
# Commuting squares in the Jones quotient tower

At admissible loop parameters the shifted row and the ordinary row of positive Jones
quotients form commuting squares for the normalized trace, even before their inclusion
graph stabilizes.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25, §§4–5.
* V. F. R. Jones and V. S. Sunder, *Introduction to subfactors*, LMS Lecture Note Series 234,
  Cambridge University Press, 1997, §5.1.
-/

public section

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ (δ : ℂ) tr)
  [hδ : Fact (δ ∈ jonesLoopParameters)]

/-- **The two-row Jones quotient tower commutes.** Inside `Q_(n+2)` the shifted copy of
`Q_(n+1)` and the ordinary copy of `Q_(n+1)` form a commuting square over their common
shifted copy of `Q_n`, for the normalized Markov trace. This holds even before the
inclusion graph stabilizes. -/
theorem isCommutingSquare_quotientShift (n : ℕ) :
    Subalgebra.IsCommutingSquare
      ((htr.quotientStrandIncl (n + 1)).comp (htr.quotientShift n)).range
      (htr.quotientShift (n + 1)).range (htr.quotientStrandIncl (n + 1)).range
      (htr.normalizedQuotientTrace hδ.out (n + 2)).toLinearMap := by
  rw [toLinearMap_normalizedQuotientTrace]
  exact htr.isCommutingSquare_quotientShift_of_ne_zero
    (isUnit_of_mem_jonesLoopParameters hδ.out).ne_zero n

end TauCeti.TemperleyLieb.IsMarkovTrace
