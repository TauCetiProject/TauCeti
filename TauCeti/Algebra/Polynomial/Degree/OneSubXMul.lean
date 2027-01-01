/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The degree of `1 - X * q`

The polynomials `p` with `p(0) = 1` are the polynomials `1 - X * q`. They are the residual
polynomials of Krylov subspace methods, where `q` ranges over the polynomials of degree less than
the number `k` of steps. This file records that this bound on `q` is the bound `deg p ≤ k`
(`Polynomial.natDegree_one_sub_X_mul_le_iff`).
-/

public section

namespace Polynomial

/-- The polynomial `1 - X * q` has degree at most `k` if and only if `q` has degree less than `k`,
the zero polynomial being allowed for `q`. -/
theorem natDegree_one_sub_X_mul_le_iff {R : Type*} [Ring R] {q : R[X]} {k : ℕ} :
    (1 - X * q).natDegree ≤ k ↔ q.degree < k := by
  rw [natDegree_le_iff_coeff_eq_zero, degree_lt_iff_coeff_zero]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · simpa [coeff_one] using h (m + 1) (Nat.lt_succ_of_le hm)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hm)
    simp [coeff_one, h m (Nat.le_of_lt_succ hm)]

end Polynomial
