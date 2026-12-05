/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Sums of coordinate-cut threshold projections

Given an integer weight `w : n → ℤ` with values in `[a, b]`, each coordinate `i` lies in the
level set `{i | t ≤ w i}` for exactly `w i - a` integer thresholds `t ∈ Finset.Ioc a b`.
Summing the indicator functions over `t ∈ Finset.Ioc a b` gives `(c : R) - a` entrywise, so the
coordinate projections `P_t = Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)` sum to
`Matrix.diagonal (fun i ↦ (w i : R) - a)`. Multiplying by a square matrix `X` and taking traces
then yields `(Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`.

## Main results

* `TauCeti.sum_Ioc_ite_le_eq_sub`:
  `∑ t ∈ Finset.Ioc a b, (if t ≤ c then (1 : R) else 0) = (c : R) - a` for `a ≤ c ≤ b`.
* `TauCeti.sum_Ioc_diagonal_ite_eq_diagonal_sub`:
  `∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =`
  `Matrix.diagonal (fun i ↦ (w i : R) - a)`.
* `TauCeti.sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub`:
  `∑ t ∈ Finset.Ioc a b, (P_t * X).trace =`
  `(Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.sum_trace_coordProj_mul` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, factored through the scalar and diagonal
  matrix identities and generalized from `ℂ` to arbitrary `[AddCommGroupWithOne R]` /
  `[NonAssocRing R]`.
-/

public section

open Finset

namespace TauCeti

/-- For integers `a ≤ c ≤ b` and any `AddCommGroupWithOne R`, the threshold indicators
`if t ≤ c then (1 : R) else 0` over `t ∈ Finset.Ioc a b` sum to `(c : R) - a`. -/
theorem sum_Ioc_ite_le_eq_sub {R : Type*} [AddCommGroupWithOne R] {a b c : ℤ}
    (ha : a ≤ c) (hb : c ≤ b) :
    ∑ t ∈ Finset.Ioc a b, (if t ≤ c then (1 : R) else 0) = (c : R) - a := by
  rw [Finset.sum_boole, Finset.Ioc_filter_le_of_le_right hb, ← Int.cast_natCast,
    Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.2 ha), Int.cast_sub]

/-- For an integer weight `w : n → ℤ` with values in `[a, b]` and any `AddCommGroupWithOne R`,
the coordinate threshold projections `Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)`
over `t ∈ Finset.Ioc a b` sum to `Matrix.diagonal (fun i ↦ (w i : R) - a)`. -/
theorem sum_Ioc_diagonal_ite_eq_diagonal_sub {n R : Type*} [DecidableEq n] [AddCommGroupWithOne R]
    {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) :
    ∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =
      Matrix.diagonal (fun i ↦ (w i : R) - a) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.diagonal_apply_eq] using sum_Ioc_ite_le_eq_sub (hw i).1 (hw i).2
  · simp only [Matrix.diagonal_apply_ne _ hij, Finset.sum_const_zero]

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
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Finset.mul_sum]

end TauCeti
