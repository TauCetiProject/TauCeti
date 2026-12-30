/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.InnerProductSpace.Coercive
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# The condition number of a coercive operator

If the real quadratic form of a bounded operator `T` on an inner product space satisfies
`c ‖x‖² ≤ re ⟪T x, x⟫` with `c > 0`, and `‖T‖ ≤ C`, then the condition number `‖T‖ ‖T⁻¹‖` is at most
`C / c` (`ContinuousLinearMap.conditionNumber_le_of_coercive`). For a preconditioned operator in the
energy inner product this is the bound that enters the convergence rate of the conjugate gradient
method.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Section 2.2, Theorem 2.7.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An operator of norm at most `C` whose real quadratic form is coercive with constant `c > 0` has
condition number at most `C / c`. No completeness is needed: a noninvertible operator has condition
number `0`. -/
theorem conditionNumber_le_of_coercive {T : E →L[𝕜] E} {c C : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) (hC : ‖T‖ ≤ C) :
    TauCeti.conditionNumber T ≤ C / c := by
  rw [TauCeti.conditionNumber_def, div_eq_mul_inv]
  exact mul_le_mul hC (T.norm_ringInverse_le_of_coercive hc hcoer) (norm_nonneg _)
    ((norm_nonneg T).trans hC)

end ContinuousLinearMap
