/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Graded

/-!
# The graded pieces of the factorial filtration: reference values

The factorial graded equivalence `R[q]/(1 - q ^ N) ≃ H_{R,N} / H_{R,N+1}` sends the class of `g`
to the class of `P_{N-1} g`. At `N = 1`, where `P_0 = 1`, the class of `q` goes to the class of
`q`. At `N = 2`, where `P_1 = 1 - q`, the class of `1 - q` goes to the class of `(1 - q) ^ 2`. At
`N = 3` the class of `q ^ 2` goes to the class of `P_2 q ^ 2`. Over `ℤ`, for `N ≥ 1`, the class of
`P_{N-1}`, the image of the class of `1`, is nonzero, and the graded piece has rank `N`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- At `N = 1`, where `P_0 = 1`, the class of `q` maps to the class of `P_0 q = q`. -/
example : factorialGradedEquiv ℤ 1 (AdjoinRoot.mk _ X) =
    Submodule.Quotient.mk ⟨fromPoly ℤ {n | 0 < n} X, by simp [factorialIdeal_one]⟩ := by
  rw [factorialGradedEquiv_mk, factorialGradedMap_apply, Submodule.Subquotient.mk_eq_mk_iff]
  simp [factorialPoly_zero]

/-- At `N = 2`, where `P_1 = 1 - q`, the class of `1 - q` maps to the class of
`P_1 (1 - q) = (1 - q) ^ 2`. -/
example : factorialGradedEquiv ℤ 2 (AdjoinRoot.mk _ (1 - X)) =
    Submodule.Quotient.mk ⟨fromPoly ℤ {n | 0 < n} ((1 - X) ^ 2),
      fromPoly_mem_factorialIdeal_iff.2 ⟨1 - X, by simp [factorialPoly_one, sq]⟩⟩ := by
  rw [factorialGradedEquiv_mk, factorialGradedMap_apply, Submodule.Subquotient.mk_eq_mk_iff]
  simp [factorialPoly_one, sq]

/-- At `N = 3` the class of `q ^ 2` maps to the class of `P_2 q ^ 2`. -/
example : factorialGradedEquiv ℤ 3 (AdjoinRoot.mk _ (X ^ 2)) =
    Submodule.Quotient.mk ⟨fromPoly ℤ {n | 0 < n} (factorialPoly ℤ 2 * X ^ 2),
      fromPoly_mem_factorialIdeal_iff.2 (dvd_mul_right _ _)⟩ := by
  rw [factorialGradedEquiv_mk, factorialGradedMap_apply]

/-- Over `ℤ`, for `N ≥ 1`, the class of `P_{N-1}` in `H_{ℤ,N} / H_{ℤ,N+1}`, the image of the class
of `1`, is nonzero. -/
example (N : ℕ) [NeZero N] : factorialGradedEquiv ℤ N (AdjoinRoot.mk _ 1) ≠ 0 := by
  rw [factorialGradedEquiv_mk, factorialGradedMap_apply, Ne, Submodule.Subquotient.mk_eq_zero_iff,
    Submodule.coe_mk, mul_one]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  simpa using fromPoly_factorialPoly_notMem_factorialIdeal (R := ℤ) M

/-- Over `ℤ` the graded piece `H_{ℤ,3} / H_{ℤ,4}` has rank `3`, and the graded piece at `0` is
zero. -/
example : Module.finrank ℤ ((factorialIdeal ℤ 3).Subquotient (factorialIdeal ℤ 4)) = 3 ∧
    Module.finrank ℤ ((factorialIdeal ℤ 0).Subquotient (factorialIdeal ℤ 1)) = 0 :=
  ⟨finrank_factorialGraded 3, finrank_factorialGraded 0⟩

end TauCeti.Examples
