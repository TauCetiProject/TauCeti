/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Algebra.Polynomial.RealClosed.Normal
import TauCeti.FieldTheory.RealClosure.Complexification

/-!
# Real polynomials with all complex roots in the closed left half-plane

`TauCeti.Algebra.Polynomial.RealClosed.Normal` treats polynomials over a real closed field `R`
with their roots in `R[i]`. This file states the result on the closed left half-plane for `R = ℝ`
with roots in `ℂ`.

## Main results

* `Polynomial.leadingCoeff_mul_coeff_nonneg_of_forall_aeval_eq_zero_re_nonpos`: if all complex roots
  of a real polynomial have nonpositive real part, then no coefficient has the sign opposite to that
  of the leading coefficient.

## References

* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Proposition 2.39, p. 47.
-/

public section

namespace Polynomial

/-- If all complex roots of a real polynomial `T` have nonpositive real part, then no coefficient of
`T` has the sign opposite to that of the leading coefficient. -/
theorem leadingCoeff_mul_coeff_nonneg_of_forall_aeval_eq_zero_re_nonpos {T : ℝ[X]}
    (h : ∀ z : ℂ, aeval z T = 0 → z.re ≤ 0) (i : ℕ) : 0 ≤ T.leadingCoeff * T.coeff i := by
  refine leadingCoeff_mul_coeff_nonneg_of_forall_re_nonpos (fun z hz ↦ ?_) i
  rw [← QuadraticAlgebra.re_equivComplex]
  refine h _ ?_
  rw [aeval_algHom_apply, ← eval_map_algebraMap, isRoot_of_mem_roots hz, map_zero]

end Polynomial
