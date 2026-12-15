/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.Polynomial.Gosper.Equation

/-!
# Checks for Gosper's equation

The instances below, over `ℚ`, exercise the degree statements for Gosper's equation
`a(X) x(X + 1) - b(X - 1) x(X) = c(X)` (Petkovšek–Wilf–Zeilberger, Section 5.4).
In Case 1 the leading terms do not cancel: `gosperOp X² X (X + 1) = X³ + X² + 1` has
`deg x + max (deg a, deg b) = 3 = deg c`. In Case 2, with `a = X + 1` and `b = X + 3`, the
solution `x = X²` has `deg x + deg a = deg c + 1`, while `x = X` gives `c = 1` and has
`deg x · lc a = 1 = B - A`, with `A = nextCoeff a = 1` and `B = nextCoeff (b(X - 1)) = 2`. For
`a = X`, `b = X + 3` the bound `gosperDegreeBound X (X + 3) (-2) = max (0 + 1) 2 = 2` is attained
by `x = X² + X + 1`. In Example 5.4.1 (`a = X`, `b = X + 2`) the homogeneous equation has the
line of solutions spanned by `X`. Without `a ≠ 0` the bound fails: `gosperOp 0 0 = 0`.
-/

open Polynomial Module

namespace TauCeti.GosperEquationChecks

/-- Case 1: `gosperOp X² X (X + 1) = X³ + X² + 1`. -/
example : gosperOp (X ^ 2 : ℚ[X]) X (X + 1) = X ^ 3 + X ^ 2 + 1 := by
  simp only [gosperOp_apply, add_comp, X_comp, one_comp]
  ring

/-- Case 1: here `deg x + max (deg a, deg b) = 1 + 2 = 3 = deg c`, and `c ≠ 0`. -/
example : (X + 1 : ℚ[X]).natDegree + max (X ^ 2 : ℚ[X]).natDegree (X : ℚ[X]).natDegree =
      (X ^ 3 + X ^ 2 + 1 : ℚ[X]).natDegree ∧ (X ^ 3 + X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
  refine natDegree_add_max_of_gosperOp_eq (by simpa using X_add_C_ne_zero (1 : ℚ))
    (Or.inl (by simp)) ?_
  simp only [gosperOp_apply, add_comp, X_comp, one_comp]
  ring

/-- Case 2, first alternative: `gosperOp (X + 1) (X + 3) X² = X² + 3X + 1`. -/
example : gosperOp (X + 1 : ℚ[X]) (X + 3) (X ^ 2) = X ^ 2 + 3 * X + 1 := by
  simp only [gosperOp_apply, add_comp, X_comp, pow_comp, ofNat_comp]
  ring

/-- Case 2, second alternative: `gosperOp (X + 1) (X + 3) X = 1`. -/
example : gosperOp (X + 1 : ℚ[X]) (X + 3) X = 1 := by
  simp only [gosperOp_apply, add_comp, X_comp, ofNat_comp]
  ring

/-- `gosperOp X (X + 3) (X² + X + 1) = -2`. -/
example : gosperOp (X : ℚ[X]) (X + 3) (X ^ 2 + X + 1) = -2 := by
  simp only [gosperOp_apply, add_comp, X_comp, pow_comp, one_comp, ofNat_comp]
  ring

/-- `gosperDegreeBound X (X + 3) (-2) = max (0 + 1) 2 = 2`, since `2 · lc X = 2 = B - A`. -/
example : gosperDegreeBound (X : ℚ[X]) (X + 3) (-2) = 2 := by
  have hB : (X + 3 : ℚ[X]).comp (X - 1) = X + C 2 := by
    simp only [add_comp, X_comp, ofNat_comp, C_ofNat]
    ring
  rw [gosperDegreeBound_eq_max (d := 2) X_ne_zero
    (by simp [hB, nextCoeff])]
  simp

/-- Example 5.4.1: `X` solves the homogeneous equation for `a = X`, `b = X + 2`. -/
example : gosperOp (X : ℚ[X]) (X + 2) X = 0 := by
  simp only [gosperOp_apply, add_comp, X_comp, ofNat_comp]
  ring

/-- Example 5.4.1: the homogeneous equation for `a = X`, `b = X + 2` has a line of solutions. -/
example : finrank ℚ (LinearMap.ker (gosperOp (X : ℚ[X]) (X + 2))) = 1 := by
  obtain ⟨_, hle⟩ := finrank_ker_gosperOp_le_one (X_ne_zero (R := ℚ)) (X + 2)
  have hX : (X : ℚ[X]) ∈ LinearMap.ker (gosperOp X (X + 2)) := by
    rw [LinearMap.mem_ker]
    simp only [gosperOp_apply, add_comp, X_comp, ofNat_comp]
    ring
  have hpos : 0 < finrank ℚ (LinearMap.ker (gosperOp (X : ℚ[X]) (X + 2))) :=
    finrank_pos_iff_exists_ne_zero.2 ⟨⟨X, hX⟩, by simp [X_ne_zero]⟩
  omega

/-- Negative control for `a ≠ 0` in the degree bound: every `x` solves `gosperOp 0 0 x = 0`. -/
example : gosperOp (0 : ℚ[X]) 0 = 0 := by
  ext x
  simp

end TauCeti.GosperEquationChecks
