/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Sums of coordinate-cut threshold projections

Given an integer weight `w : n → ℤ` with values in `[a, b]`, each coordinate `i` lies in the
level set `{i | t ≤ w i}` for exactly `w i - a` integer thresholds `t ∈ Finset.Ioc a b`.
Summing the indicator functions over `t ∈ Finset.Ioc a b` gives `(w i : R) - a` at coordinate `i`,
so the coordinate projections `P_t = Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)`
sum to `Matrix.diagonal (fun i ↦ (w i : R) - a)`.

## Main results

* `TauCeti.sum_Ioc_diagonal_ite_eq_diagonal_sub`:
  `∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =`
  `Matrix.diagonal (fun i ↦ (w i : R) - a)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): factored out of
  `New.DiscreteSeries.sum_trace_coordProj_mul` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean` and generalized from `ℂ` to arbitrary
  `[AddCommGroupWithOne R]`.
-/

public section

namespace TauCeti

/-- For an integer weight `w : n → ℤ` with values in `[a, b]` and any `AddCommGroupWithOne R`,
the coordinate threshold projections `Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)`
over `t ∈ Finset.Ioc a b` sum to `Matrix.diagonal (fun i ↦ (w i : R) - a)`. -/
theorem sum_Ioc_diagonal_ite_eq_diagonal_sub {n R : Type*} [DecidableEq n] [AddCommGroupWithOne R]
    {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) :
    ∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =
      Matrix.diagonal (fun i ↦ (w i : R) - a) := by
  refine (map_sum (Matrix.diagonalAddMonoidHom n R) _ _).symm.trans
    (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  rw [Finset.sum_apply]
  exact Finset.sum_Ioc_ite_le_eq_sub (hw i).1 (hw i).2

end TauCeti
