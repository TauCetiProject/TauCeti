/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Cover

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
  refine card_le_mul_card_image_of_maps_to (fun x hx ↦ mem_coe.1 (hfC x hx)) _ fun c _ ↦ ?_
  obtain h₀ | ⟨x₀, hx₀⟩ := ({x ∈ A | f x = c} : Finset E).eq_empty_or_nonempty
  · simp [h₀]
  rw [mem_filter] at hx₀
  -- Translating the fibre of `c` by `-x₀` maps it injectively into the short differences.
  refine card_le_card_of_injOn (· - x₀) (fun x hx ↦ ?_) fun x _ y _ hxy ↦ sub_left_injective hxy
  rw [mem_coe, mem_filter] at hx ⊢
  refine ⟨sub_mem_sub hx.1 hx₀.1, ?_⟩
  calc ‖x - x₀‖ ≤ ‖x - c‖ + ‖c - x₀‖ := norm_sub_le_norm_sub_add_norm_sub x c x₀
    _ = ‖x - f x‖ + ‖x₀ - f x₀‖ := by rw [hx.2, hx₀.2, norm_sub_rev c x₀]
    _ ≤ r + r := add_le_add (hf x hx.1) (hf x₀ hx₀.1)
    _ = 2 * r := (two_mul _).symm
