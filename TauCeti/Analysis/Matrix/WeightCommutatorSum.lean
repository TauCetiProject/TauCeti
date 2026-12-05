/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Int.Interval
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Sums of squared Frobenius norms of coordinate-cut commutators

Given an integer weight `w : n → ℤ` with values in `[a, b]`, the coordinate projections
`P_t = diagonal (fun i ↦ if t ≤ w i then 1 else 0)` for `t ∈ (a, b]` separate indices `i` and `j`
at exactly `|w i - w j|` thresholds. Summing the squared Frobenius norms of the commutators
`⁅P_t, X⁆` over `t ∈ Finset.Ioc a b` therefore yields the gap-weighted quadratic form
`∑ i, ∑ j, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2`.

## Main results

* `Matrix.frobenius_norm_sq_lie_diagonal_ite`: for a coordinate projection `P` onto `{i | p i}`,
  `‖⁅P, X⁆‖ ^ 2 = ∑ i, ∑ j, if p i ↔ p j then 0 else ‖X i j‖ ^ 2`.
* `Matrix.sum_Ioc_frobenius_norm_sq_lie_diagonal_le`: for `w : n → ℤ` bounded in `[a, b]`,
  `∑ t ∈ Finset.Ioc a b, ‖⁅P_t, X⁆‖ ^ 2 = ∑ i, ∑ j, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.sum_norm_lie_coordProj_sq` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`, generalized from `ℂ` to arbitrary
  `[SeminormedRing R]`.
-/

public section

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- The squared Frobenius norm of the commutator of `X` with the coordinate projection onto
`{i | p i}` equals the sum of `‖X i j‖ ^ 2` over pairs `(i, j)` separated by `p`. -/
theorem frobenius_norm_sq_lie_diagonal_ite {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedRing R] (p : n → Prop) [DecidablePred p] (X : Matrix n n R) :
    ‖⁅Matrix.diagonal (fun i ↦ if p i then (1 : R) else 0), X⁆‖ ^ 2 =
      ∑ i : n, ∑ j : n, if p i ↔ p j then 0 else ‖X i j‖ ^ 2 := by
  rw [frobenius_norm_lie_diagonal_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]

/-- For an integer weight `w : n → ℤ` with values in `[a, b]`, the squared Frobenius norms of the
commutators `⁅P_t, X⁆` with the coordinate projections `P_t` onto `{i | t ≤ w i}` (`a < t ≤ b`)
sum to `∑ i, ∑ j, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2`. -/
theorem sum_Ioc_frobenius_norm_sq_lie_diagonal_le {n R : Type*} [Fintype n] [DecidableEq n]
    [SeminormedRing R] {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b)
    (X : Matrix n n R) :
    ∑ t ∈ Finset.Ioc a b,
        ‖⁅Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0), X⁆‖ ^ 2 =
      ∑ i : n, ∑ j : n, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2 := by
  have hcard (i j : n) :
      (#({t ∈ Finset.Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)}) : ℤ) = |w i - w j| := by
    have hfilt : {t ∈ Finset.Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)} =
        Finset.Ioc (w i ⊓ w j) (w i ⊔ w j) := by
      ext t
      simp only [mem_filter, mem_Ioc, inf_lt_iff, le_sup_iff]
      have hi := hw i
      have hj := hw j
      omega
    rw [hfilt, Int.card_Ioc, max_sub_min_eq_abs', Int.toNat_of_nonneg (abs_nonneg _)]
  simp only [frobenius_norm_sq_lie_diagonal_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  exact congrArg (· * ‖X i j‖ ^ 2) (by exact_mod_cast hcard i j)

end Matrix
