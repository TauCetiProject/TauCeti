/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Continuity
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Norms of finite sums compared through a contraction

Let `Q` be an additive map between seminormed groups that does not increase norms,
`‖Q y‖ ≤ ‖y‖`. If each term `f i` of a finite sum is within `C` of `Q (g i)`, then the sum of the
`f i` is at most the sum of the `g i` plus `n C`, where `n` is the number of terms
(`TauCeti.norm_sum_le_norm_sum_add_card_mul`). Typical contractions are orthogonal projections
and their complements, which compare a sum with its component in a subspace.

If the squared norms of a family of `N` terms sum to at most `C` times the squared norm of one of
them, `x k`, then the Cauchy–Schwarz inequality for the other `N - 1` terms bounds the sum of the
norms by `(1 + √((N - 1) (C - 1))) ‖x k‖` (`TauCeti.sum_norm_le_of_sum_norm_sq_le`).

In a locally finite linear order, every sum over an interval `(a, b]` inside `[A, B]` is the
difference of the sums over `(A, b]` and `(A, a]`, so its extended norm is at most twice the largest
extended norm of a sum over `(A, j]` with `j ≤ B` (`TauCeti.eNorm_sum_Ioc_le_two_mul_iSup`). This
reduces maximal bounds for all interval sums to maximal bounds for the sums started at `A`.

A finite sum can also be split along an increasing sequence of finite sets `Λ k`: if the sums over
subsets of `Λ (k + 1) \ Λ k` have extended norm at most `D k`, then the sums over sets that are
disjoint from `Λ 0` and contained in some `Λ K` have extended norm at most `∑ k, D k`
(`TauCeti.eNorm_sum_sdiff_le_tsum`).

If the terms of a sum are bounded by `C`, translating the summation set `F` by an element `m` of a
left cancellative multiplication changes the sum by at most `|mF ∆ F| C`
(`Finset.norm_sum_mul_left_sub_sum_le`).

For nondecreasing levels in a preorder satisfying `N i < N (i + B)` for every `i`, completing
a prefix to a full level changes a bounded sum by at most `B` times the summand bound
(`Monotone.norm_finsum_sub_sum_range_le`).
-/

public section

open scoped ENNReal Pointwise symmDiff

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

/-- If `∑ i ∈ s, ‖x i‖² ≤ C ‖x k‖²` for some `k ∈ s`, then
`∑ i ∈ s, ‖x i‖ ≤ (1 + √((#s - 1) (C - 1))) ‖x k‖`. -/
theorem sum_norm_le_of_sum_norm_sq_le {ι E : Type*} [SeminormedAddGroup E] {s : Finset ι}
    {x : ι → E} {k : ι} (hk : k ∈ s) {C : ℝ} (h : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ C * ‖x k‖ ^ 2) :
    ∑ i ∈ s, ‖x i‖ ≤ (1 + √((s.card - 1) * (C - 1))) * ‖x k‖ := by
  classical
  rw [← Finset.add_sum_erase _ _ hk] at h ⊢
  rw [add_mul, one_mul]
  gcongr
  rw [← Real.sqrt_sq (norm_nonneg (x k)), ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
  have hcard : ((s.erase k).card : ℝ) = s.card - 1 := by
    rw [Finset.card_erase_of_mem hk, Nat.cast_pred (Finset.card_pos.mpr ⟨k, hk⟩)]
  rw [← hcard, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- In a locally finite linear order, every sum over an interval `(a, b]` inside `[A, B]` has
extended norm at most twice the supremum of the extended norms of the sums over `(A, j]` with
`j ≤ B`. -/
theorem eNorm_sum_Ioc_le_two_mul_iSup {ι E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι]
    [SeminormedAddCommGroup E] (x : ι → E) {A B a b : ι} (hA : A ≤ a) (hB : b ≤ B) :
    ‖∑ k ∈ Finset.Ioc a b, x k‖ₑ ≤ 2 * ⨆ j ≤ B, ‖∑ k ∈ Finset.Ioc A j, x k‖ₑ := by
  rcases le_total a b with hab | hba
  · rw [eq_sub_of_add_eq' (Finset.sum_Ioc_add_sum_Ioc x hA hab), two_mul]
    exact eNorm_sub_le.trans (add_le_add (le_iSup₂_of_le b hB le_rfl)
      (le_iSup₂_of_le a (hab.trans hB) le_rfl))
  · simp [Finset.Ioc_eq_empty_of_le hba]

/-- Let `Λ` be an increasing sequence of finite sets such that sums of `g` over subsets of
`Λ (k + 1)` that are disjoint from `Λ k` have extended norm at most `D k`. If the sum of `g` over
`B \ Λ K` has extended norm zero for some `K`, for instance because `B ⊆ Λ K`, then the sum over
`B \ Λ 0` has extended norm at most `∑ k, D k`. -/
theorem eNorm_sum_sdiff_le_tsum {ι E : Type*} [DecidableEq ι] [TopologicalSpace E]
    [ESeminormedAddCommMonoid E] {g : ι → E} {Λ : ℕ → Finset ι} (hΛ : Monotone Λ) {D : ℕ → ℝ≥0∞}
    (hD : ∀ k, ∀ B ⊆ Λ (k + 1), Disjoint B (Λ k) → ‖∑ i ∈ B, g i‖ₑ ≤ D k)
    {B : Finset ι} {K : ℕ} (hB : ‖∑ i ∈ B \ Λ K, g i‖ₑ = 0) :
    ‖∑ i ∈ B \ Λ 0, g i‖ₑ ≤ ∑' k, D k := by
  have htelescope (K : ℕ) : ‖∑ i ∈ B \ Λ 0, g i‖ₑ ≤
      ∑ k ∈ Finset.range K, D k + ‖∑ i ∈ B \ Λ K, g i‖ₑ := by
    induction K with
    | zero => simp
    | succ K ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, add_assoc]
      gcongr
      have hsub : (B \ Λ K) \ Λ (K + 1) = B \ Λ (K + 1) := by
        rw [Finset.sdiff_sdiff_left',
          Finset.inter_eq_right.2 (Finset.sdiff_subset_sdiff le_rfl (hΛ K.le_succ))]
      rw [← Finset.sum_inter_add_sum_sdiff (B \ Λ K) (Λ (K + 1)), hsub]
      refine (eNorm_add_le _ _).trans ?_
      gcongr
      exact hD _ _ Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_left Finset.sdiff_disjoint)
  exact ((htelescope K).trans_eq (by rw [hB, add_zero])).trans (sum_le_tsum _)

end TauCeti

namespace Finset

/-- If multiplication on `M` is left cancellative and `‖f n‖ ≤ C` for all `n`, then translating the
summation set `F` by `m` changes `∑ n ∈ F, f n` by at most `|mF ∆ F| C`. -/
@[to_additive /-- If addition on `M` is left cancellative and `‖f n‖ ≤ C` for all `n`, then
translating the summation set `F` by `m` changes `∑ n ∈ F, f n` by at most `|(m + F) ∆ F| C`. -/]
theorem norm_sum_mul_left_sub_sum_le {M V : Type*} [Mul M] [IsLeftCancelMul M]
    [DecidableEq M] [SeminormedAddCommGroup V] {f : M → V} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C)
    (F : Finset M) (m : M) :
    ‖∑ n ∈ F, f (m * n) - ∑ n ∈ F, f n‖ ≤ #((m • F) ∆ F) * C := by
  have hsum : ∑ n ∈ F, f (m * n) = ∑ n ∈ m • F, f n := by
    simp only [smul_finset_def, smul_eq_mul]
    rw [sum_image fun _ _ _ _ h ↦ mul_left_cancel h]
  have hdisj : Disjoint ((m • F) \ F) (F \ (m • F)) := disjoint_sdiff_sdiff
  rw [hsum, ← sum_sdiff_sub_sum_sdiff, Finset.symmDiff_def, card_union_of_disjoint hdisj,
    Nat.cast_add, add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (norm_sum_le_of_le _ fun n _ ↦ hf n).trans_eq (sum_const C)

end Finset

open Finset in
/-- If `N` is nondecreasing and `N i < N (i + B)` and `‖f i‖ ≤ C` for every `i`, then the sum of
`f` over indices with `N i ≤ N n` differs from the sum over `range n` by at most `B * C` in norm. -/
theorem Monotone.norm_finsum_sub_sum_range_le {α : Type*} [Preorder α] {N : ℕ → α} {B : ℕ}
    {E : Type*} [SeminormedAddCommGroup E]
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B))
    {f : ℕ → E} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    ‖(∑ᶠ (i) (_ : N i ≤ N n), f i) - ∑ i ∈ range n, f i‖ ≤ B * C := by
  classical
  let S := (range (n + B)).filter fun i ↦ N i ≤ N n
  have hmem (i : ℕ) : i ∈ S ↔ N i ≤ N n := by
    simp only [S, mem_filter, mem_range]
    exact and_iff_right_of_imp fun hi ↦ lt_of_not_ge fun h ↦ (hB n).not_ge ((hmono h).trans hi)
  have hsub : range n ⊆ S := fun i hi ↦ (hmem i).mpr (hmono (mem_range.mp hi).le)
  have hcard : #(S \ range n) ≤ B := by
    rw [card_sdiff_of_subset hsub, card_range]
    have hle : #S ≤ n + B := (card_filter_le _ _).trans_eq (card_range _)
    omega
  have heq : (∑ᶠ (i) (_ : N i ≤ N n), f i) = ∑ i ∈ S, f i := by
    rw [← finsum_mem_coe_finset]
    exact finsum_congr fun i ↦ by rw [mem_coe, hmem]
  rw [heq, ← sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ fun i _ ↦ hf i).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ((norm_nonneg _).trans (hf 0))
