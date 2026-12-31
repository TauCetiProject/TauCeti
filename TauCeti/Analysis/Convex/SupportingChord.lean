/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Order
import Mathlib.Tactic.Linarith

/-!
# Chords of a convex function that support it at finitely many points

A convex function `f` on a convex subset `s` of an ordered field need not have a supporting line
at a point `m` of `s`: at an endpoint of `s` the one-sided slopes may be unbounded. The line
through `(m, f m)` and a second point `(p, f p)` of the graph still lies below the graph at every
point of `s` outside the open interval between `m` and `p`. Taking for `p` the nearest point of
a finite set gives a line through `(m, f m)` below the graph at all points of that set. The two
chords from an interior point of `s` to a point on either side of it bound `f` below on all of `s`,
so that a convex function on a bounded set is bounded below.

## Main results

* `ConvexOn.add_secant_mul_sub_le`: the chord through `m` and `p` lies below the graph outside
  the open interval between them.
* `ConvexOn.exists_forall_mem_add_mul_sub_le`: a line through `(m, f m)` below the graph at all
  points of a finite subset of the domain.
* `ConvexOn.bddBelow_image`, `ConcaveOn.bddAbove_image`: a convex function on a bounded set is
  bounded below, and a concave one is bounded above.
-/

public section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜}

/-- The chord of a convex function through the points over `m` and `p` lies below the graph at
every point `y` of the domain that is not strictly between `m` and `p`: points on the side of `m`
away from `p`, and points beyond `p`. -/
theorem ConvexOn.add_secant_mul_sub_le (hf : ConvexOn 𝕜 s f) {m p y : 𝕜} (hm : m ∈ s)
    (hp : p ∈ s) (hy : y ∈ s) (hpm : p ≠ m) (hyp : y < m → y ≤ p) (hpy : m < y → p ≤ y) :
    f m + (f p - f m) / (p - m) * (y - m) ≤ f y := by
  rcases lt_trichotomy y m with h | rfl | h
  · have h₁ := mul_le_mul_of_nonpos_right (hf.secant_mono hm hy hp h.ne hpm (hyp h))
      (sub_neg.2 h).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne)] at h₁
    linarith
  · simp
  · have h₁ := mul_le_mul_of_nonneg_right (hf.secant_mono hm hp hy hpm h.ne' (hpy h))
      (sub_pos.2 h).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')] at h₁
    linarith

/-- For a convex function `f` on `s` and a finite set `t` of points of `s`, some line through
`(m, f m)` lies below the graph of `f` at all points of `t`. The point `m` may be an endpoint of
`s`, where no supporting line on all of `s` need exist; for `m` outside `s` the points of `t` lie
on one side of `m` and every steep enough line will do. -/
theorem ConvexOn.exists_forall_mem_add_mul_sub_le (hf : ConvexOn 𝕜 s f) (m : 𝕜) (t : Finset 𝕜)
    (ht : ∀ y ∈ t, y ∈ s) : ∃ c, ∀ y ∈ t, f m + c * (y - m) ≤ f y := by
  by_cases hr : (t.filter (m < ·)).Nonempty
  · have hb := Finset.mem_filter.1 (Finset.min'_mem _ hr)
    by_cases hm : m ∈ s
    · -- The chord to the nearest point of `t` on the right.
      exact ⟨_, fun y hy ↦ hf.add_secant_mul_sub_le hm (ht _ hb.1) (ht y hy) hb.2.ne'
        (fun h ↦ (h.trans hb.2).le) fun h ↦ Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, h⟩)⟩
    · -- All of `t` lies to the right of `m`: take a slope below all the secant slopes.
      obtain ⟨M, hM⟩ := (t.image fun y ↦ (f m - f y) / (y - m)).exists_le
      refine ⟨-M, fun y hy ↦ ?_⟩
      have hmy : m < y := lt_of_not_ge fun h ↦
        hm (hf.1.ordConnected.out (ht y hy) (ht _ hb.1) ⟨h, hb.2.le⟩)
      have h₁ := (div_le_iff₀ (sub_pos.2 hmy)).1 (hM _ (Finset.mem_image_of_mem _ hy))
      linarith
  by_cases hl : (t.filter (· < m)).Nonempty
  · have ha := Finset.mem_filter.1 (Finset.max'_mem _ hl)
    have hle (y : 𝕜) (hy : y ∈ t) : y ≤ m := not_lt.1 fun h ↦ hr ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩
    by_cases hm : m ∈ s
    · -- No point of `t` on the right: the chord to the nearest point on the left.
      exact ⟨_, fun y hy ↦ hf.add_secant_mul_sub_le hm (ht _ ha.1) (ht y hy) ha.2.ne
        (fun h ↦ Finset.le_max' _ y (Finset.mem_filter.2 ⟨hy, h⟩))
        fun h ↦ ((hle y hy).not_gt h).elim⟩
    · -- All of `t` lies to the left of `m`: take a slope above all the secant slopes.
      obtain ⟨M, hM⟩ := (t.image fun y ↦ (f m - f y) / (m - y)).exists_le
      refine ⟨M, fun y hy ↦ ?_⟩
      have hym : y < m := lt_of_le_of_ne (hle y hy) fun h ↦ hm (h ▸ ht y hy)
      have h₁ := (div_le_iff₀ (sub_pos.2 hym)).1 (hM _ (Finset.mem_image_of_mem _ hy))
      linarith
  · refine ⟨0, fun y hy ↦ ?_⟩
    have hym : y = m := le_antisymm
      (not_lt.1 fun h ↦ hr ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩)
      (not_lt.1 fun h ↦ hl ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩)
    simp [hym]

/-- A convex function on a bounded subset of an ordered field is bounded below. -/
theorem ConvexOn.bddBelow_image (hf : ConvexOn 𝕜 s f) (hl : BddBelow s) (hu : BddAbove s) :
    BddBelow (f '' s) := by
  rcases s.subsingleton_or_nontrivial with hs | hs
  · exact (hs.image f).finite.bddBelow
  obtain ⟨q, hq, r, hr, hqr⟩ := hs.exists_lt
  obtain ⟨p, hqp, hpr⟩ := exists_between hqr
  have hp : p ∈ s := hf.1.ordConnected.out hq hr ⟨hqp.le, hpr.le⟩
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hu
  set A := (f q - f p) / (q - p)
  set B := (f r - f p) / (r - p)
  refine ⟨f p - (|A| + |B|) * (b - a), Set.forall_mem_image.2 fun t ht ↦ ?_⟩
  have hbound (C : 𝕜) : -(|C| * (b - a)) ≤ C * (t - p) := by
    refine (abs_le.1 ((abs_mul C (t - p)).trans_le ?_)).1
    gcongr
    exact abs_sub_le_iff.2 ⟨sub_le_sub (hb ht) (ha hp), sub_le_sub (hb hp) (ha ht)⟩
  have hab : 0 ≤ b - a := sub_nonneg.2 ((ha hp).trans (hb hp))
  have hA := mul_nonneg (abs_nonneg A) hab
  have hB := mul_nonneg (abs_nonneg B) hab
  -- The chord from `p` to `r` lies below the graph on the left of `p`, that to `q` on the right.
  rcases le_total t p with h | h
  · have h₁ := hf.add_secant_mul_sub_le hp hr ht hpr.ne' (fun h' ↦ h'.le.trans hpr.le)
      fun h' ↦ absurd h' h.not_gt
    linarith [hbound B]
  · have h₁ := hf.add_secant_mul_sub_le hp hq ht hqp.ne (fun h' ↦ absurd h' h.not_gt)
      fun h' ↦ hqp.le.trans h'.le
    linarith [hbound A]

/-- A concave function on a bounded subset of an ordered field is bounded above. -/
theorem ConcaveOn.bddAbove_image (hf : ConcaveOn 𝕜 s f) (hl : BddBelow s) (hu : BddAbove s) :
    BddAbove (f '' s) := by
  obtain ⟨c, hc⟩ := hf.neg.bddBelow_image hl hu
  exact ⟨-c, Set.forall_mem_image.2 fun t ht ↦ le_neg_of_le_neg (hc (Set.mem_image_of_mem _ ht))⟩
