/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Norms and finite sums

Let `Q` be an additive map between seminormed groups that does not increase norms,
`‖Q y‖ ≤ ‖y‖`. If each term `f i` of a finite sum is within `C` of `Q (g i)`, then the sum of the
`f i` is at most the sum of the `g i` plus `n C`, where `n` is the number of terms
(`TauCeti.norm_sum_le_norm_sum_add_card_mul`). Typical contractions are orthogonal projections
and their complements, which compare a sum with its component in a subspace.

In a locally finite linear order, every sum over an interval `(a, b]` inside `[A, B]` is the
difference of the sums over `(A, b]` and `(A, a]`, so its extended norm is at most twice the largest
extended norm of a sum over `(A, j]` with `j ≤ B` (`TauCeti.eNorm_sum_Ioc_le_two_mul_iSup`). This
reduces maximal bounds for all interval sums to maximal bounds for the sums started at `A`.

A finite sum of positive powers of norms is nonpositive only when every term vanishes
(`TauCeti.sum_norm_pow_nonpos_iff`), as used for sums of squares of coordinates.
-/

public section

namespace TauCeti

/-- If `Q` is an additive map with `‖Q y‖ ≤ ‖y‖` and `‖f i - Q (g i)‖ ≤ C` for every `i ∈ s`, then
`‖∑ i ∈ s, f i‖ ≤ ‖∑ i ∈ s, g i‖ + #s C`. -/
theorem norm_sum_le_norm_sum_add_card_mul {ι E F 𝓕 : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] {Q : 𝓕}
    (hQ : ∀ y, ‖Q y‖ ≤ ‖y‖) {s : Finset ι} {f : ι → F} {g : ι → E} {C : ℝ}
    (h : ∀ i ∈ s, ‖f i - Q (g i)‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ ‖∑ i ∈ s, g i‖ + s.card * C := by
  calc ‖∑ i ∈ s, f i‖ = ‖Q (∑ i ∈ s, g i) + ∑ i ∈ s, (f i - Q (g i))‖ := by
        rw [map_sum, ← Finset.sum_add_distrib]
        simp only [add_sub_cancel]
    _ ≤ ‖∑ i ∈ s, g i‖ + s.card * C :=
      (norm_add_le _ _).trans (add_le_add (hQ _) (norm_sum_le_of_le s h |>.trans_eq (by simp)))

/-- In a locally finite linear order, every sum over an interval `(a, b]` inside `[A, B]` has
extended norm at most twice the supremum of the extended norms of the sums over `(A, j]` with
`j ≤ B`. -/
theorem eNorm_sum_Ioc_le_two_mul_iSup {ι E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι]
    [SeminormedAddCommGroup E] (x : ι → E) {A B a b : ι} (hA : A ≤ a) (hB : b ≤ B) :
    ‖∑ k ∈ Finset.Ioc a b, x k‖ₑ ≤ 2 * ⨆ j ≤ B, ‖∑ k ∈ Finset.Ioc A j, x k‖ₑ := by
  rcases le_total a b with hab | hba
  · rw [eq_sub_of_add_eq' (Finset.sum_Ioc_consecutive' x hA hab), two_mul]
    exact eNorm_sub_le.trans (add_le_add (le_iSup₂_of_le b hB le_rfl)
      (le_iSup₂_of_le a (hab.trans hB) le_rfl))
  · simp [Finset.Ioc_eq_empty_of_le hba]

/-- A finite sum of `n`-th powers of norms, for `n ≠ 0`, is nonpositive exactly when every term is
zero. -/
theorem sum_norm_pow_nonpos_iff {ι E : Type*} [NormedAddGroup E] {s : Finset ι} {f : ι → E} {n : ℕ}
    (hn : n ≠ 0) : ∑ i ∈ s, ‖f i‖ ^ n ≤ 0 ↔ ∀ i ∈ s, f i = 0 := by
  have h0 : ∀ i ∈ s, 0 ≤ ‖f i‖ ^ n := fun i _ ↦ by positivity
  rw [(Finset.sum_nonneg h0).ge_iff_eq', Finset.sum_eq_zero_iff_of_nonneg h0]
  simp [hn]

end TauCeti
