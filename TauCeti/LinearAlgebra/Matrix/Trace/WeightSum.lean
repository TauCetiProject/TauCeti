/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace sums of coordinate-cut threshold projections

Given an integer weight `w : n → ℤ` with values in `[a, b]`, each coordinate `i` lies in the
level set `{i | t ≤ w i}` for exactly `w i - a` integer thresholds `t ∈ Finset.Ioc a b`.
Summing the traces `(P_t * X).trace` of the coordinate projections
`P_t = Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)` against a matrix `X` over
`t ∈ Finset.Ioc a b` therefore yields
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
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, generalized from `ℂ` to arbitrary
  `[NonAssocRing R]`.
-/

public section

open Finset

namespace TauCeti

/-- For an integer weight `w : n → ℤ` with values in `[a, b]` and any square matrix `X` over a
non-associative ring `R`, the traces `(P_t * X).trace` of the coordinate projections `P_t` onto
`{i | t ≤ w i}` (`a < t ≤ b`) sum to
`(diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`. -/
theorem sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocRing R] {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) (X : Matrix n n R) :
    ∑ t ∈ Finset.Ioc a b, (Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) * X).trace =
      (Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace := by
  have hcard (i : n) : (#({t ∈ Finset.Ioc a b | t ≤ w i}) : ℤ) = w i - a := by
    have hfilt : {t ∈ Finset.Ioc a b | t ≤ w i} = Finset.Ioc a (w i) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      have hi := hw i
      omega
    rw [hfilt, Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.2 (hw i).1)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← sub_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  exact congrArg (· * X i i) (by rw [← Int.cast_sub, ← hcard i, Int.cast_natCast])

end TauCeti
