/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Polynomials in the Jacobi elliptic sine

For every modulus, the range of `sn` contains the range of the real sine function,
so its values determine a real polynomial.
-/

public section

open TauCeti.Real

namespace Polynomial

/-- A real polynomial that vanishes at every value of `sn` is zero. -/
theorem eq_zero_of_eval_jacobiSn {k : ℝ} {A : ℝ[X]}
    (hA : ∀ x, A.eval (jacobiSn k x) = 0) : A = 0 := by
  refine eq_zero_of_infinite_isRoot A (Real.range_sin_infinite.mono ?_)
  rintro _ ⟨x, rfl⟩
  change A.eval (Real.sin x) = 0
  rcases lt_or_ge (k ^ 2) 1 with hk | hk
  · simpa only [jacobiSn_def, jacobiAm_legendreF hk] using hA (legendreF x k)
  · simpa only [jacobiSn_def, jacobiAm_of_one_le_sq hk, id_eq] using hA x

end Polynomial
