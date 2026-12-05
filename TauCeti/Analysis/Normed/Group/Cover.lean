/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Combinatorics.Additive.ImageCard

/-!
# Covers in seminormed groups

## Main results

* `Metric.IsCover.exists_norm_sub_le`: every point of a set covered by `N` at radius `ε` lies
  within `ε` of some point of `N`, stated with the norm of the difference.
* `Metric.IsCover.card_le_card_filter_norm_le_mul_card`: the pigeonhole principle for differences.
  If a finite set `A` is covered by a finite set `C` at radius `r`, then `#A` is at most `#C` times
  the number of differences `x - y` with `x, y ∈ A` and `‖x - y‖ ≤ 2 r`.
* `Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall`: its finite-dimensional form.
  A finite set `A` in a closed ball of radius `R` of a real space of dimension `d` has at most
  `(1 + 2 R / r) ^ d` times as many elements as `A - A` has elements of norm at most `2 r`. In the
  plane this bounds the points of a progression in a disc of radius `l R₀` by `O(l²)` times its
  short differences, the last step of Tao and Vu's bound on weak elements (Lemma 9.1).

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, Lemmas 6.4 and 9.1.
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

/-- **Pigeonhole principle for differences in finite dimension.** A finite set `A` in a closed ball
of radius `R` of a finite-dimensional real seminormed space has at most `(1 + 2 R / r) ^ dim E`
times as many elements as there are elements of `A - A` of norm at most `2 r`, for `r > 0`. -/
theorem Finset.card_le_mul_card_filter_norm_le_of_subset_closedBall {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    {A : Finset E} {x : E} {R r : ℝ≥0} (hr : r ≠ 0) (hA : (A : Set E) ⊆ closedBall x R) :
    (#A : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E * #{z ∈ A - A | ‖z‖ ≤ 2 * r} := by
  obtain ⟨N, -, hN, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hr hA
  calc (#A : ℝ) ≤ #{z ∈ A - A | ‖z‖ ≤ 2 * r} * #N :=
        mod_cast hN.card_le_card_filter_norm_le_mul_card
    _ ≤ #{z ∈ A - A | ‖z‖ ≤ 2 * r} * (1 + 2 * R / r) ^ Module.finrank ℝ E := by gcongr
    _ = _ := mul_comm _ _
