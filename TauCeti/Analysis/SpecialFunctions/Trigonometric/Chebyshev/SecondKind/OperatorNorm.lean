/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.SecondKind.Bound

/-!
# The Chebyshev polynomials of the second kind at a self-adjoint contraction

If `a` is a self-adjoint element, with spectrum in `[-1, 1]`, of an algebra with an isometric real
continuous functional calculus (for instance, a bounded self-adjoint operator on a real Hilbert
space), then the bound `|U_n x| ≤ |n + 1|` on `[-1, 1]`
(`Polynomial.Chebyshev.abs_eval_U_real_le`) gives `‖U_n(a)‖ ≤ |n + 1|`.

## Main statements

* `Polynomial.Chebyshev.norm_aeval_U_le`: `‖U_n(a)‖ ≤ |n + 1|`.
-/

public section

namespace Polynomial.Chebyshev

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- For a self-adjoint element `a` with spectrum in `[-1, 1]`, the element `U_n(a)` has norm at
most `|n + 1|`. -/
theorem norm_aeval_U_le {a : A} (ha : IsSelfAdjoint a) (h : spectrum ℝ a ⊆ Set.Icc (-1) 1)
    (n : ℤ) : ‖aeval a (U ℝ n)‖ ≤ |(n : ℝ) + 1| := by
  rw [← cfc_polynomial (U ℝ n) a]
  exact norm_cfc_le (abs_nonneg _) fun t ht ↦ abs_eval_U_real_le n (abs_le.2 (h ht))

end Polynomial.Chebyshev
