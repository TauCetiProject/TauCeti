/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.SecondKind.Bound

/-!
# The Chebyshev polynomials of the second kind at a self-adjoint contraction

If `S` is a bounded self-adjoint operator on a real Hilbert space with `|⟪S v, v⟫| ≤ ‖v‖²` for
all `v`, then its spectrum lies in `[-1, 1]`, so the bound `|U_n x| ≤ |n + 1|` on `[-1, 1]`
(`Polynomial.Chebyshev.abs_eval_U_real_le`) and the continuous functional calculus give
`‖U_n(S)‖ ≤ |n + 1|`.

## Main statements

* `Polynomial.Chebyshev.norm_aeval_U_le`: `‖U_n(S)‖ ≤ |n + 1|`.
-/

public section

open scoped InnerProductSpace

namespace Polynomial.Chebyshev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a self-adjoint operator `S` with `|⟪S v, v⟫| ≤ ‖v‖²`, the operator `U_n(S)` has norm at
most `|n + 1|`. -/
theorem norm_aeval_U_le {S : E →L[ℝ] E} (hS : IsSelfAdjoint S)
    (h : ∀ v, |⟪S v, v⟫_ℝ| ≤ ‖v‖ ^ 2) (n : ℤ) :
    ‖aeval S (U ℝ n)‖ ≤ |(n : ℝ) + 1| := by
  rw [← cfc_polynomial (U ℝ n) S]
  refine norm_cfc_le (abs_nonneg _) fun t ht ↦ abs_eval_U_real_le n (abs_le.2 ⟨?_, ?_⟩)
  · exact ContinuousLinearMap.spectrum_subset_Ici_of_forall_mul_norm_sq_le_inner S
      (fun v ↦ by simpa using (abs_le.1 (h v)).1) ht
  · exact ContinuousLinearMap.spectrum_subset_Iic_of_forall_inner_le_mul_norm_sq S
      (fun v ↦ by simpa using (abs_le.1 (h v)).2) ht

end Polynomial.Chebyshev
