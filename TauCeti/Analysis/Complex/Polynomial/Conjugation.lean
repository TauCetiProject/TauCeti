/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Real coefficient descent for complex polynomials

A complex polynomial fixed by conjugation of its coefficients comes from a real polynomial.
-/

public section

namespace Polynomial

open scoped ComplexConjugate

/-- A complex polynomial whose coefficients are fixed by conjugation lifts to a real polynomial. -/
theorem exists_map_of_map_conj_eq {p : ℂ[X]}
    (hp : p.map (starRingEnd ℂ) = p) : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = p := by
  apply (mem_lifts p).1
  apply (lifts_iff_coeff_lifts p).2
  intro n
  have h := congrArg (fun r : ℂ[X] ↦ r.coeff n) hp
  rw [coeff_map] at h
  exact ⟨(p.coeff n).re, Complex.conj_eq_iff_re.1 h⟩

end Polynomial
