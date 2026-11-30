/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.Algebra.LinearRecurrence.Nondegenerate
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# The Fibonacci recurrence is nondegenerate

A check of the nondegeneracy API of `TauCeti.Algebra.LinearRecurrence.Nondegenerate` on the
Fibonacci recurrence `Real.fibRec`, whose characteristic roots are the golden ratio and its
conjugate. It lives apart from the generic nondegeneracy module so that the latter does not
import the real golden-ratio theory.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), Chapter 8,
  §8.4, pp. 172–175.
-/

open Polynomial

namespace LinearRecurrence

/-- The Fibonacci recurrence over `ℚ` has nonzero constant term, and the quotient of its two
distinct characteristic roots has infinite multiplicative order. -/
example : (Real.fibRec : LinearRecurrence ℚ).IsNondegenerate := by
  refine (isNondegenerate_iff_pow _).mpr
    ⟨by simp [Real.fibRec_charPoly_eq], fun {θ θ'} hθ hθ' hne n hn heq ↦ ?_⟩
  have hquad {x : AlgebraicClosure ℚ}
      (hx : x ∈ (Real.fibRec : LinearRecurrence ℚ).charPoly.rootSet (AlgebraicClosure ℚ)) :
      x ^ 2 - (x + 1) = 0 := by
    simpa [Real.fibRec_charPoly_eq] using aeval_eq_zero_of_mem_rootSet hx
  have hsum : θ + θ' = 1 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hquad hθ - hquad hθ'
  have hprod : θ * θ' = -1 := by
    linear_combination θ * hsum - hquad hθ
  have hfib : (Nat.fib n : AlgebraicClosure ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have hdiff := TauCeti.lucasU_add_mul_mul_sub θ θ' n
  rw [hsum, hprod, TauCeti.lucasU_one_neg_one, heq, sub_self] at hdiff
  exact (mul_ne_zero hfib (sub_ne_zero.mpr hne)) hdiff

end LinearRecurrence
