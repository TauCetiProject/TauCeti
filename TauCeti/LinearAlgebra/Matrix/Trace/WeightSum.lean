/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Diagonal.WeightSum

/-!
# Sums of coordinate-cut threshold projections

Given an integer weight `w : n → ℤ` with values in `[a, b]`, the coordinate projections
`P_t = Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)` over `t ∈ Finset.Ioc a b` sum to
`Matrix.diagonal (fun i ↦ (w i : R) - a)` (`TauCeti.sum_Ioc_diagonal_ite_eq_diagonal_sub`).
Multiplying by a square matrix `X` and taking traces then yields
`(Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`.

## Main results

* `TauCeti.sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub`:
  `∑ t ∈ Finset.Ioc a b, (P_t * X).trace =`
  `(Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.sum_trace_coordProj_mul` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, factored through the diagonal matrix
  identity and generalized from `ℂ` to arbitrary `[NonAssocRing R]`.
-/

public section

namespace TauCeti

/-- For an integer weight `w : n → ℤ` with values in `[a, b]` and any square matrix `X` over a
non-associative ring `R`, the traces `(P_t * X).trace` of the coordinate projections `P_t` onto
`{i | t ≤ w i}` (`a < t ≤ b`) sum to
`(diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`. -/
theorem sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocRing R] {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) (X : Matrix n n R) :
    ∑ t ∈ Finset.Ioc a b, (Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) * X).trace =
      (Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_Ioc_diagonal_ite_eq_diagonal_sub hw,
    ← Matrix.diagonal_sub (fun i ↦ (w i : R)) (fun _ ↦ (a : R)), Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  rw [← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

end TauCeti
