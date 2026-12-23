/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LinearRecurrence.Polynomial
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Basic

/-!
# Hypergeometric terms as solutions of first-order recurrences

A sequence is a hypergeometric term if and only if it belongs to the kernel of some
`Polynomial.firstOrderRecurrenceMap p q` with `p ≠ 0`.
-/

public section

namespace TauCeti

open LinearMap Polynomial

/-- Hypergeometric terms are precisely the solutions of first-order polynomial recurrences
with nonzero leading polynomial. -/
theorem isHypergeometricTerm_iff_exists_mem_ker_firstOrderRecurrenceMap
    {K : Type*} [Field K] {t : ℕ → K} :
    IsHypergeometricTerm t ↔ ∃ p q : K[X], p ≠ 0 ∧ t ∈ ker (firstOrderRecurrenceMap p q) := by
  simp only [isHypergeometricTerm_iff, mem_ker_firstOrderRecurrenceMap_iff]

end TauCeti
