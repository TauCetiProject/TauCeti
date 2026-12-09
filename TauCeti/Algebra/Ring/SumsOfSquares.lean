/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of squares as finite families

Mathlib defines the sums of squares of a semiring by the inductive predicate `IsSumSq`. This file
records the equivalent description by finite families: `s` is a sum of squares exactly when
`s = ∑_{i < m} qᵢ²` for some `m` and some `q₀, …, q_{m-1}`
(`TauCeti.isSumSq_iff_exists_eq_sum_sq`).
Statements that inspect the individual squares, such as the restrictions on their exponents when
`s` is a polynomial, start from this family.
-/

public section

namespace TauCeti

/-- An element of a semiring is a sum of squares exactly when it is the sum of the squares of a
finite family `q : Fin m → R`. -/
theorem isSumSq_iff_exists_eq_sum_sq {R : Type*} [Semiring R] {s : R} :
    IsSumSq s ↔ ∃ (m : ℕ) (q : Fin m → R), s = ∑ i, q i ^ 2 := by
  refine ⟨fun hs ↦ ?_, fun ⟨m, q, hs⟩ ↦ ?_⟩
  · induction hs with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨m, q, rfl⟩ := ih
      exact ⟨m + 1, Fin.cons a q, by simp [Fin.sum_univ_succ, sq]⟩
  · simpa only [hs, sq] using IsSumSq.sum_mul_self Finset.univ q

end TauCeti
