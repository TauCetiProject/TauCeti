/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Markov
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Finset.Powerset

/-!
# Pair counts of finite configurations

For a finite configuration `x` in a space with a distance, `closePairs R x` is the number of pairs
of points of `x` at distance at most `R`, and `pairsIn a b x` the number of pairs at a distance in
`(a, b]`. These are the statistics of pairwise interaction point processes: the Strauss function
(`Finite/Strauss/Basic.lean`) is built from `closePairs`, the multiscale function
(`Finite/Multiscale.lean`) from `pairsIn`.

Adding a point increases both counts by at most the number of points. In a pseudometric space,
adding a point `ξ ∉ x` adds one pair for every point of `x` at a distance in the given range from
`ξ`, and `pairsIn a b` is the difference `closePairs b - closePairs (min a b)`. In a metric space,
distinct points are at a positive distance, so `pairsIn a b = closePairs b` for `a ≤ 0`.

## Main definitions

* `TauCeti.Probability.closePairs R x`: the number of pairs of points of `x` at distance at most
  `R`.
* `TauCeti.Probability.pairsIn a b x`: the number of pairs of points of `x` at a distance in
  `(a, b]`.

## Main results

* `TauCeti.Probability.closePairs_le_choose`, `TauCeti.Probability.closePairs_eq_choose`: there
  are at most `n(x).choose 2` close pairs, with equality when all distinct points are within `R`.
* `TauCeti.Probability.closePairs_insert`, `TauCeti.Probability.pairsIn_insert`: adding a point
  `ξ ∉ x` adds one pair for every point of `x` in the given distance range from `ξ`.
* `TauCeti.Probability.pairsIn_insert_le`, `TauCeti.Probability.pow_pairsIn_insert_le`: for any
  distance, adding a point increases `pairsIn a b` by at most the number of points.
* `TauCeti.Probability.closePairs_eq_zero_iff`, `TauCeti.Probability.pairsIn_eq_zero_iff`: there
  is no pair exactly when the distances of distinct points lie outside the given range.
* `TauCeti.Probability.closePairs_min_add_pairsIn`: in a pseudometric space, the pairs at
  distance at most `min a b` together with those at a distance in `(a, b]` are the pairs at
  distance at most `b`.
* `TauCeti.Probability.pairsIn_of_nonpos`: in a metric space, `pairsIn a b = closePairs b` for
  `a ≤ 0`.

The insertion formula `TauCeti.Probability.closePairs_insert` is adapted from B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>), file
`MSSS/GibbsPointProcesses/Finite.lean` (`straussDensity`, `strauss_properties`); the formula for
`pairsIn` is derived from it at two radii.
-/

public section

open Finset

namespace TauCeti.Probability

/-! ### Pair counts for a general distance -/

section Dist

variable {S : Type*} [Dist S] {x y : Finset S}

open Classical in
/-- The number of pairs of points of `x` at distance at most `R`: the number of two-point subsets
of `x` all of whose distances, in both orders and from each point to itself, are at most `R`. In a
pseudometric space it is the number of unordered pairs of distinct points at distance at most
`R`, and it is `0` for `R < 0`. -/
noncomputable def closePairs (R : ℝ) (x : Finset S) : ℕ :=
  #{y ∈ x.powersetCard 2 | IsClique (fun a b ↦ dist a b ≤ R) y}

open Classical in
theorem closePairs_def (R : ℝ) (x : Finset S) :
    closePairs R x = #{y ∈ x.powersetCard 2 | IsClique (fun a b ↦ dist a b ≤ R) y} :=
  (rfl)

/-- A configuration with at most one point has no close pair. -/
theorem closePairs_of_card_le_one (R : ℝ) (hx : #x ≤ 1) : closePairs R x = 0 := by
  rw [closePairs_def, powersetCard_eq_empty.2 (by omega), filter_empty, card_empty]

@[simp]
theorem closePairs_empty (R : ℝ) : closePairs R (∅ : Finset S) = 0 :=
  closePairs_of_card_le_one R (by simp)

@[simp]
theorem closePairs_singleton (R : ℝ) (ξ : S) : closePairs R {ξ} = 0 :=
  closePairs_of_card_le_one R (by simp)

/-- The number of close pairs is monotone in the configuration. -/
theorem closePairs_mono (R : ℝ) (hyx : y ⊆ x) : closePairs R y ≤ closePairs R x := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono hyx))

/-- There are at most `(#x).choose 2` close pairs in a configuration. -/
theorem closePairs_le_choose (R : ℝ) (x : Finset S) : closePairs R x ≤ (#x).choose 2 := by
  classical
  rw [closePairs_def, ← card_powersetCard]
  exact card_filter_le _ _

open Classical in
/-- The number of pairs of points of `x` at a distance in `(a, b]`: the number of two-point
subsets of `x` any two distinct points of which are at a distance in `(a, b]`, in both orders.
In a pseudometric space it is the number of unordered pairs of distinct points at a distance in
`(a, b]`. -/
noncomputable def pairsIn (a b : ℝ) (x : Finset S) : ℕ :=
  #{y ∈ x.powersetCard 2 | ((y : Finset S) : Set S).Pairwise fun u v ↦ a < dist u v ∧ dist u v ≤ b}

open Classical in
theorem pairsIn_def (a b : ℝ) (x : Finset S) : pairsIn a b x =
    #{y ∈ x.powersetCard 2 |
      ((y : Finset S) : Set S).Pairwise fun u v ↦ a < dist u v ∧ dist u v ≤ b} :=
  (rfl)

/-- A configuration with at most one point has no pair. -/
theorem pairsIn_of_card_le_one (a b : ℝ) (hx : #x ≤ 1) : pairsIn a b x = 0 := by
  rw [pairsIn_def, powersetCard_eq_empty.2 (by omega), filter_empty, card_empty]

@[simp]
theorem pairsIn_empty (a b : ℝ) : pairsIn a b (∅ : Finset S) = 0 :=
  pairsIn_of_card_le_one a b (by simp)

@[simp]
theorem pairsIn_singleton (a b : ℝ) (ξ : S) : pairsIn a b {ξ} = 0 :=
  pairsIn_of_card_le_one a b (by simp)

/-- The number of pairs at a distance in `(a, b]` is monotone in the configuration. -/
theorem pairsIn_mono (a b : ℝ) (hyx : y ⊆ x) : pairsIn a b y ≤ pairsIn a b x := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono hyx))

/-- Adding a point to a configuration adds at most one pair at a distance in `(a, b]` for every
point of the configuration. -/
theorem pairsIn_insert_le [DecidableEq S] (a b : ℝ) (ξ : S) (x : Finset S) :
    pairsIn a b (insert ξ x) ≤ pairsIn a b x + #x := by
  classical
  by_cases hξ : ξ ∈ x
  · rw [insert_eq_of_mem hξ]
    omega
  rw [pairsIn_def, pairsIn_def, powersetCard_succ_insert hξ, filter_union]
  refine (card_union_le _ _).trans (add_le_add le_rfl ?_)
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

/-- Adding a point to a configuration `x` of at most `d` points multiplies `c ^ pairsIn a b x` by
at most `max 1 c ^ d`, for `c ≥ 0`. -/
theorem pow_pairsIn_insert_le [DecidableEq S] {α : Type*} [MonoidWithZero α]
    [LinearOrder α] [ZeroLEOneClass α] [PosMulMono α] {c : α} (hc : 0 ≤ c)
    (a b : ℝ) (ξ : S) {d : ℕ} (hx : #x ≤ d) :
    c ^ pairsIn a b (insert ξ x) ≤ c ^ pairsIn a b x * max 1 c ^ d := by
  rcases le_total c 1 with h | h
  · exact (pow_le_pow_of_le_one hc h (pairsIn_mono a b (subset_insert ξ x))).trans
      (le_mul_of_one_le_right (pow_nonneg hc _) (one_le_pow₀ (le_max_left _ _)))
  · rw [max_eq_right h, ← pow_add]
    exact pow_le_pow_right₀ h ((pairsIn_insert_le a b ξ x).trans (add_le_add le_rfl hx))

end Dist

/-! ### Insertion in a pseudometric space -/

section PseudoMetric

variable {S : Type*} [PseudoMetricSpace S] {a b R : ℝ} {x : Finset S} {ξ : S}

/-- If all distinct points of a configuration are within distance `R`, every unordered pair
is a close pair. -/
theorem closePairs_eq_choose (hx : (x : Set S).Pairwise fun ξ η ↦ dist ξ η ≤ R) :
    closePairs R x = (#x).choose 2 := by
  classical
  rw [closePairs_def, filter_eq_self.2 ?_, card_powersetCard]
  intro y hy
  obtain ⟨hyx, hy2⟩ := mem_powersetCard.1 hy
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hy2
  have hd := hx (hyx (by simp)) (hyx (by simp)) hab
  simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hd] using hd

/-- Adding a point `ξ ∉ x` to a configuration adds one close pair for every point of `x` within
distance `R` of `ξ`. -/
theorem closePairs_insert [DecidableEq S] (R : ℝ) (hξ : ξ ∉ x) :
    closePairs R (insert ξ x) = closePairs R x + #{η ∈ x | dist ξ η ≤ R} := by
  classical
  rw [closePairs_def, closePairs_def, powersetCard_succ_insert hξ, filter_union,
    card_union_of_disjoint]
  · congr 1
    refine (card_bij (fun η _ ↦ {ξ, η}) (fun η hη ↦ ?_) (fun η hη η' hη' h ↦ ?_)
      fun y hy ↦ ?_).symm
    · rw [mem_filter] at hη ⊢
      refine ⟨mem_image.2 ⟨{η}, by simpa using hη.1, rfl⟩, ?_⟩
      simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hη.2] using hη.2
    · have hne : η ≠ ξ := fun h ↦ hξ (h ▸ (mem_filter.1 hη).1)
      have : η ∈ ({ξ, η'} : Finset S) := h ▸ by simp
      simpa [hne] using this
    · obtain ⟨hy, hd⟩ := mem_filter.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨hzx, hz1⟩ := mem_powersetCard.1 hz
      obtain ⟨η, rfl⟩ := card_eq_one.1 hz1
      exact ⟨η, mem_filter.2 ⟨hzx (mem_singleton_self η),
        ((isClique_insert.1 hd).2.1 η (mem_singleton_self η)).1⟩, rfl⟩
  · refine disjoint_filter_filter (disjoint_left.2 fun y hy hy' ↦ ?_)
    obtain ⟨z, -, rfl⟩ := mem_image.1 hy'
    exact hξ ((mem_powersetCard.1 hy).1 (mem_insert_self ξ z))

/-- A configuration has no close pair exactly when its distinct points are more than `R`
apart. -/
theorem closePairs_eq_zero_iff :
    closePairs R x = 0 ↔ (x : Set S).Pairwise fun ξ η ↦ R < dist ξ η := by
  classical
  rw [closePairs_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h ξ hξ η hη hne ↦ lt_of_not_ge fun hd ↦ ?_, fun h y hy hd ↦ ?_⟩
  · apply h (mem_powersetCard.2 ⟨insert_subset hξ (singleton_subset_iff.2 hη), card_pair hne⟩)
    simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hd] using hd
  · obtain ⟨hyx, hy2⟩ := mem_powersetCard.1 hy
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hy2
    exact (h (hyx (by simp)) (hyx (by simp)) hab).not_ge
      ((isClique_insert.1 hd).2.1 b (mem_singleton_self b)).1

/-- The pairs at distance at most `b` are those at distance at most `min a b` and those at a
distance in `(a, b]`: `pairsIn a b` is the difference of two close pair counts. -/
theorem closePairs_min_add_pairsIn (a b : ℝ) (x : Finset S) :
    closePairs (min a b) x + pairsIn a b x = closePairs b x := by
  classical
  let P (r : ℝ) (y : Finset S) := IsClique (fun u v ↦ dist u v ≤ r) y
  have hp (r : ℝ) (u v : S) : P r {u, v} ↔ dist u v ≤ r := by
    simp only [P, isClique_insert, isClique_singleton, mem_singleton, forall_eq,
      dist_self, dist_comm v u]
    grind [dist_nonneg]
  rw [closePairs_def, pairsIn_def, closePairs_def]
  refine Eq.trans ?_ (card_filter_add_card_filter_not (s := (x.powersetCard 2).filter (P b)) (P a))
  simp only [filter_filter]
  congr 2
  · apply filter_congr
    intro y hy
    obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hy).2
    exact (hp _ u v).trans (by rw [le_min_iff, hp, hp, and_comm])
  · apply filter_congr
    intro y hy
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hy).2
    rw [coe_pair, Set.pairwise_pair, hp, hp]
    simp [huv, dist_comm v u, and_comm]

/-- Adding a point `ξ ∉ x` to a configuration adds one pair at a distance in `(a, b]` for every
point of `x` at a distance in `(a, b]` from `ξ`. -/
theorem pairsIn_insert [DecidableEq S] (a b : ℝ) (hξ : ξ ∉ x) :
    pairsIn a b (insert ξ x) = pairsIn a b x + #{η ∈ x | a < dist ξ η ∧ dist ξ η ≤ b} := by
  have h := closePairs_min_add_pairsIn a b (insert ξ x)
  rw [closePairs_insert _ hξ, closePairs_insert _ hξ, ← closePairs_min_add_pairsIn a b x] at h
  have split := card_filter_add_card_filter_not (s := x.filter fun η ↦ dist ξ η ≤ b)
    (fun η ↦ dist ξ η ≤ a)
  have hmin : x.filter (fun η ↦ dist ξ η ≤ b ∧ dist ξ η ≤ a) =
      x.filter (fun η ↦ dist ξ η ≤ min a b) := filter_congr (by grind)
  have hinterval : x.filter (fun η ↦ dist ξ η ≤ b ∧ ¬dist ξ η ≤ a) =
      x.filter (fun η ↦ a < dist ξ η ∧ dist ξ η ≤ b) := filter_congr (by grind)
  rw [filter_filter, filter_filter, hmin, hinterval] at split
  omega

/-- A configuration has no pair at a distance in `(a, b]` exactly when the distance of any two
distinct points lies outside `(a, b]`. -/
theorem pairsIn_eq_zero_iff :
    pairsIn a b x = 0 ↔ (x : Set S).Pairwise fun u v ↦ ¬(a < dist u v ∧ dist u v ≤ b) := by
  classical
  have : Std.Symm (α := S) (fun u v ↦ ¬(a < dist u v ∧ dist u v ≤ b)) :=
    ⟨fun u v h ↦ by rwa [dist_comm]⟩
  induction x using Finset.induction_on with
  | empty => simp
  | @insert ξ x hξ ih =>
    rw [pairsIn_insert a b hξ, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff,
      coe_insert, Set.pairwise_insert_of_symm_of_notMem (by simpa using hξ)]
    exact and_congr ih Iff.rfl

end PseudoMetric

/-! ### Metric spaces -/

section Metric

variable {S : Type*} [MetricSpace S]

/-- In a metric space, for `a ≤ 0`, the pairs at a distance in `(a, b]` are the pairs at distance
at most `b`, since distinct points are at a positive distance. -/
theorem pairsIn_of_nonpos {a : ℝ} (ha : a ≤ 0) (b : ℝ) (x : Finset S) :
    pairsIn a b x = closePairs b x := by
  have h : closePairs (min a b) x = 0 := closePairs_eq_zero_iff.2 fun u _ v _ huv ↦
    (min_le_left a b).trans_lt (ha.trans_lt (dist_pos.2 huv))
  rw [← closePairs_min_add_pairsIn a b x, h, zero_add]

end Metric

end TauCeti.Probability
