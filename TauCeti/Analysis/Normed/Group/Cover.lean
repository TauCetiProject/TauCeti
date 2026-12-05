/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Cover

import TauCeti.Combinatorics.Additive.ImageCard

/-!
# Covers in seminormed groups

## Main results

* `Metric.IsCover.exists_norm_sub_le`: every point of a set covered by `N` at radius `ε` lies
  within `ε` of some point of `N`, stated with the norm of the difference.
* `Metric.IsCover.card_le_card_filter_norm_le_mul_card`: the pigeonhole principle for differences.
  If a finite set `A` is covered by a finite set `C` at radius `r`, then `#A` is at most `#C` times
  the number of differences `x - y` with `x, y ∈ A` and `‖x - y‖ ≤ 2 r`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, Lemma 6.4.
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
