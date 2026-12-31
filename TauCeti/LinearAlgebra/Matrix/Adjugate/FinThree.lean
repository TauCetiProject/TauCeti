/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The trace of the adjugate of a `3 × 3` matrix

For a `3 × 3` matrix `M` over a commutative ring, write its characteristic polynomial as
`X³ - e₁(M) X² + e₂(M) X - e₃(M)`. Then `e₁(M) = tr M`, `e₃(M) = det M`, and the linear coefficient
`e₂(M)` is the trace of the adjugate. Over a field, `eᵢ(M)` is the `i`-th elementary symmetric
function of the eigenvalues of `M` in a splitting field of the characteristic polynomial, counted
with multiplicity.

This file works directly with the trace of the adjugate. It proves Newton's identity
`2 e₂(M) = e₁(M)² - tr(M²)` and the formula `e₂(M²) = e₂(M)² - 2 e₁(M) e₃(M)` for the square of `M`.

## Main results

* `Matrix.two_mul_trace_adjugate_fin_three`: `2 tr(adj M) = (tr M)² - tr(M²)`.
* `Matrix.trace_adjugate_mul_self_fin_three`: `tr(adj(M²)) = tr(adj M)² - 2 tr(M) det(M)`.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Newton's identity for a `3 × 3` matrix: twice the trace of the adjugate is the square of the
trace minus the trace of the square. -/
theorem two_mul_trace_adjugate_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    2 * M.adjugate.trace = M.trace ^ 2 - (M * M).trace := by
  rw [adjugate_fin_three, trace_fin_three, trace_fin_three, trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one, cons_val]
  ring

/-- The trace of the adjugate of the square of a `3 × 3` matrix. -/
theorem trace_adjugate_mul_self_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    (M * M).adjugate.trace = M.adjugate.trace ^ 2 - 2 * M.trace * M.det := by
  -- Newton's identity for `adj M`, as `adj (adj M) = det M • M` and `adj (M * M) = adj M * adj M`.
  have h := two_mul_trace_adjugate_fin_three M.adjugate
  rw [adjugate_adjugate', trace_smul, Fintype.card_fin, smul_eq_mul, ← adjugate_mul_distrib] at h
  linear_combination h

end Matrix
