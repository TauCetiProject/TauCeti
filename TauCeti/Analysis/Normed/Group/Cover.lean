/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Combinatorics.Additive.ImageCard
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Covers in seminormed groups

## Main results

* `Metric.IsCover.exists_norm_sub_le`: every point of a set covered by `N` at radius `ε` lies
  within `ε` of some point of `N`, stated with the norm of the difference.
* `Metric.IsCover.card_le_card_filter_norm_le_mul_card`: the pigeonhole principle for differences.
  If a finite set `A` is covered by a finite set `C` at radius `r`, then `#A` is at most `#C` times
  the number of differences `x - y` with `x, y ∈ A` and `‖x - y‖ ≤ 2 r`.
* `Metric.IsSeparated.card_add_eq_mul_card`: packing by disjoint translates. If the points of `C`
  are more than `2 ρ` apart and every element of `S` has norm at most `ρ`, then the sums `c + s`
  are pairwise distinct, so `#(C + S) = #C * #S`.
* `Metric.packingNumber_two_mul_mul_card_le_card_add` and
  `Metric.exists_isCover_card_mul_card_le_card_add`: for a finite set `A` and such an `S`, the
  packing number of `A` at scale `2 ρ` times `#S` is at most `#(A + S)`, and `A` has a `2 ρ`-net
  `C ⊆ A` with `#C * #S ≤ #(A + S)`.

The pigeonhole principle bounds `#A` from above by the size of a cover times a count of short
differences. The packing bounds go the other way: they bound the size of a net, or the packing
number, from above by a ratio of cardinalities. For a symmetric generalized arithmetic progression
`Q` and `S = {x ∈ Q | ‖x‖ ≤ ρ}`, this bounds the metric entropy of subsets of a dilate of `Q` in
terms of the dispersion `#Q / #{x ∈ Q | ‖x‖ ≤ 1}`. Tao and Vu use both kinds of count in their
proof that the weak elements of a progression have small metric entropy.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, Lemma 6.4 and the proof of Lemma 9.1.
-/

public section

open Metric Finset
open scoped NNReal Pointwise

/-- A point of a set covered by `N` at radius `ε` is within `ε` of some point of `N`. -/
theorem Metric.IsCover.exists_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {ε : NNReal} {s N : Set E} (h : IsCover ε s N) {x : E} (hx : x ∈ s) :
    ∃ u ∈ N, ‖x - u‖ ≤ ε := by
  obtain ⟨u, hu, hxu⟩ : ∃ u : E, u ∈ N ∧ x ∈ closedBall u ε := by
    simpa only [Set.mem_iUnion, exists_prop] using h.subset_iUnion_closedBall hx
  exact ⟨u, hu, by simpa only [mem_closedBall, dist_eq_norm] using hxu⟩

/-- **Pigeonhole principle for differences** (Tao–Vu, Lemma 6.4). If a finite set `A` is covered
by a finite set `C` at radius `r`, then `#A` is at most `#C` times the number of elements of
`A - A` of norm at most `2 r`. -/
theorem Metric.IsCover.card_le_card_filter_norm_le_mul_card {E : Type*} [SeminormedAddCommGroup E]
    [DecidableEq E] {r : ℝ≥0} {A C : Finset E} (h : IsCover r (A : Set E) C) :
    #A ≤ #{x ∈ A - A | ‖x‖ ≤ 2 * r} * #C := by
  choose! f hfC hf using fun x (hx : x ∈ A) ↦ h.exists_norm_sub_le hx
  -- Two points of `A` with the same centre differ by a short difference.
  refine (card_le_card_mul_card_image_of_sub_mem (g := f) fun x hx y hy hxy ↦ ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.2 fun x hx ↦ mem_coe.1 (hfC x hx))))
  refine mem_filter.2 ⟨sub_mem_sub hx hy, ?_⟩
  calc ‖x - y‖ ≤ ‖x - f x‖ + ‖f x - y‖ := norm_sub_le_norm_sub_add_norm_sub x (f x) y
    _ = ‖x - f x‖ + ‖y - f y‖ := by rw [hxy, norm_sub_rev (f y) y]
    _ ≤ r + r := add_le_add (hf x hx) (hf y hy)
    _ = 2 * r := (two_mul _).symm

/-- **Packing by disjoint translates.** If the points of `C` are more than `2 ρ` apart and every
element of `S` has norm at most `ρ`, then the sums `c + s` with `c ∈ C` and `s ∈ S` are pairwise
distinct, so `C + S` has exactly `#C * #S` elements. -/
theorem Metric.IsSeparated.card_add_eq_mul_card {E : Type*} [SeminormedAddGroup E]
    [DecidableEq E] {ρ : ℝ≥0} {C S : Finset E} (hC : IsSeparated (2 * ρ : ℝ≥0) (C : Set E))
    (hS : ∀ x ∈ S, ‖x‖ ≤ ρ) : #(C + S) = #C * #S := by
  -- `c + s` lies in the closed ball of radius `ρ` about `c`, and these balls are disjoint.
  have hball : ∀ c, ∀ s ∈ S, c + s ∈ closedBall c ((2 * ρ : ℝ≥0) / 2 : ℝ≥0) := fun c s hs ↦ by
    rw [mem_closedBall, dist_self_add_left, mul_div_cancel_left₀ _ two_ne_zero]
    exact hS s hs
  refine card_add_iff.2 fun p hp q hq (hpq : p.1 + p.2 = q.1 + q.2) ↦ ?_
  rw [Set.mem_prod, mem_coe, mem_coe] at hp hq
  have h₁ : p.1 = q.1 := by
    by_contra hne
    refine Set.disjoint_left.1 (hC.pairwiseDisjoint_closedBall hp.1 hq.1 hne) (hball _ _ hp.2) ?_
    exact hpq ▸ hball _ _ hq.2
  exact Prod.ext h₁ (add_left_cancel (hpq.trans (by rw [h₁])))

/-- If every element of `S` has norm at most `ρ`, then a finite set `A` has a `2 ρ`-net `C ⊆ A`
with as many elements as the packing number of `A` at scale `2 ρ` and with `#C * #S ≤ #(A + S)`.
The net is a maximal `2 ρ`-separated subset of `A`. -/
private theorem exists_isCover_encard_eq_packingNumber_card_mul_card_le_card_add {E : Type*}
    [SeminormedAddGroup E] [DecidableEq E] {ρ : ℝ≥0} (A : Finset E) {S : Finset E}
    (hS : ∀ x ∈ S, ‖x‖ ≤ ρ) :
    ∃ C : Finset E, C ⊆ A ∧ IsCover (2 * ρ) (A : Set E) C ∧
      (#C : ℕ∞) = packingNumber (2 * ρ) (A : Set E) ∧ #C * #S ≤ #(A + S) := by
  have hfin : packingNumber (2 * ρ) (A : Set E) ≠ ⊤ :=
    ((packingNumber_le_encard_self _).trans_lt A.finite_toSet.encard_lt_top).ne
  have hMA : maximalSeparatedSet (2 * ρ) (A : Set E) ⊆ A := maximalSeparatedSet_subset
  have hMf := A.finite_toSet.subset hMA
  refine ⟨hMf.toFinset, by simpa using hMA, by simpa using isCover_maximalSeparatedSet hfin, ?_,
    ?_⟩
  · rw [← hMf.encard_eq_coe_toFinset_card, encard_maximalSeparatedSet hfin]
  · have hsep : IsSeparated (2 * ρ : ℝ≥0) (hMf.toFinset : Set E) := by
      rw [hMf.coe_toFinset]
      exact isSeparated_maximalSeparatedSet
    rw [← hsep.card_add_eq_mul_card hS]
    exact card_le_card (add_subset_add_right (by simpa using hMA))

/-- **Packing bound.** If every element of `S` has norm at most `ρ`, then the packing number of a
finite set `A` at scale `2 ρ`, times `#S`, is at most `#(A + S)`: the translates of `S` by a
`2 ρ`-separated subset of `A` are disjoint subsets of `A + S`. -/
theorem Metric.packingNumber_two_mul_mul_card_le_card_add {E : Type*} [SeminormedAddGroup E]
    [DecidableEq E] {ρ : ℝ≥0} (A : Finset E) {S : Finset E} (hS : ∀ x ∈ S, ‖x‖ ≤ ρ) :
    packingNumber (2 * ρ) (A : Set E) * #S ≤ #(A + S) := by
  obtain ⟨C, -, -, hC, hCS⟩ :=
    exists_isCover_encard_eq_packingNumber_card_mul_card_le_card_add A hS
  rw [← hC]
  exact_mod_cast hCS

/-- **Nets from packing.** If every element of `S` has norm at most `ρ`, then a finite set `A` has
a `2 ρ`-net `C ⊆ A` with `#C * #S ≤ #(A + S)`. -/
theorem Metric.exists_isCover_card_mul_card_le_card_add {E : Type*} [SeminormedAddGroup E]
    [DecidableEq E] {ρ : ℝ≥0} (A : Finset E) {S : Finset E} (hS : ∀ x ∈ S, ‖x‖ ≤ ρ) :
    ∃ C : Finset E, C ⊆ A ∧ IsCover (2 * ρ) (A : Set E) C ∧ #C * #S ≤ #(A + S) := by
  obtain ⟨C, hCA, hcov, -, hCS⟩ :=
    exists_isCover_encard_eq_packingNumber_card_mul_card_le_card_add A hS
  exact ⟨C, hCA, hcov, hCS⟩
