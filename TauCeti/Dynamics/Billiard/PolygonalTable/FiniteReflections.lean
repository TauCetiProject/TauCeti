/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Trajectory
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Finitely many reflections in bounded time

A billiard trajectory in a polygonal table `P` that does not reach a vertex makes only finitely
many reflections in every bounded time interval: its collision times tend to infinity
(`TauCeti.PolygonalTable.PointsInward.tendsto_collisionTime_atTop`). More precisely, on every
interval `[0, t]` before the trajectory reaches a vertex there are finitely many collisions
(`TauCeti.PolygonalTable.PointsInward.finite_setOf_collisionTime_le`), so the number of
reflections up to time `t` is the index of the last collision before `t`
(`TauCeti.PolygonalTable.PointsInward.mem_Ico_collisionTime_reflectionCount`), and the trajectory
`TauCeti.PolygonalTable.trajectory` is the billiard trajectory at every such time `t ≥ 0`.

The proof uses the **angular momentum** of a state `(x, v)` about a point `c`, the cross product
`(x − c) × v = Im (conj (x − c) · v)`, the signed distance from `c` to the oriented line of the
state. It does not change along the free flight, since `conj v · v = 1` is real
(`TauCeti.PolygonalTable.im_conj_hitPoint_sub_mul`), and a reflection in a side whose line passes
through `c` changes only its sign, since the side reflection fixes `x − c` and reverses cross
products (`TauCeti.PolygonalTable.im_conj_sub_mul_bounce`). If infinitely many collisions happened
in bounded time, the collision points would converge to a vertex `c`
(`TauCeti.PolygonalTable.PointsInward.exists_mem_vertexSet_tendsto_collisionState`). Near `c` the
frontier lies on the sides through `c`
(`TauCeti.PolygonalTable.exists_ball_inter_frontier_subset_biUnion_side`), so from some collision
on, the absolute value of the angular momentum about `c` would be constant. It is at most the
distance from the collision point to `c`, which tends to `0`; so it would vanish, and the
trajectory would run along a line through `c`. But a trajectory hitting the relative interior of
a side is not parallel to that side, so its line misses the other points of the side, such as
its endpoint `c` (`TauCeti.PolygonalTable.PointsInward.im_conj_sub_mul_ne_zero`).

This replaces the unfolding of a corner (`TauCeti.Billiard.encard_wedgeReflectionTimes_le`) in
the usual argument by a conserved quantity, and needs no local model of the table at a vertex
beyond the sides through it.

## Main results

* `TauCeti.PolygonalTable.im_conj_sub_mul_bounce`: a reflection in a side through `c` reverses the
  angular momentum about `c`.
* `TauCeti.PolygonalTable.PointsInward.tendsto_collisionTime_atTop`: the collision times of a
  trajectory that never reaches a vertex tend to infinity.
* `TauCeti.PolygonalTable.PointsInward.finite_setOf_collisionTime_le`: finitely many reflections
  in `[0, t]` before the trajectory reaches a vertex.
* `TauCeti.PolygonalTable.PointsInward.mem_Ico_collisionTime_reflectionCount`: every time
  `t ≥ 0` before the trajectory reaches a vertex lies between the last collision up to `t` and
  the next one.

## References

* S. Tabachnikov, *Geometry and Billiards*, Chapter 7.
* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
-/

public section

open Set Metric Topology Filter ComplexConjugate

namespace TauCeti

namespace PolygonalTable

variable {T : PolygonalTable}

/-- **The angular momentum is conserved along the free flight**: the hit point `y = x + τ v`
satisfies `(y − c) × v = (x − c) × v`. -/
theorem im_conj_hitPoint_sub_mul (x c : ℂ) (v : Circle) :
    (conj (T.hitPoint x v - c) * v).im = (conj (x - c) * v).im := by
  have h : conj (T.hitPoint x v - c) * v =
      conj (x - c) * v + (T.flightTime x v : ℂ) * (conj (v : ℂ) * v) := by
    rw [hitPoint_def, map_sub, map_add, map_mul, Complex.conj_ofReal, map_sub]
    ring
  rw [h, Circle.conj_coe_mul_self, mul_one, Complex.add_im, Complex.ofReal_im, add_zero]

/-- **A reflection in a side through `c` reverses the angular momentum about `c`.** If the state
`q = (x, v)` hits the relative interior of a side `S` containing `c`, the state after the
reflection has angular momentum `(y − c) × σ_S v = −((x − c) × v)`. -/
theorem im_conj_sub_mul_bounce {q : ℂ × Circle} {s : T.Side} {c : ℂ} (hc : c ∈ T.side s)
    (hs : T.hitPoint q.1 q.2 ∈ T.sideInterior s) :
    (conj ((T.bounce q).1 - c) * (T.bounce q).2).im = -(conj (q.1 - c) * q.2).im := by
  have hline := (Billiard.sideReflection_eq_self_iff s.direction _).2 <| by
    rw [← sideHeight_def]
    exact sideHeight_eq_zero_of_mem_side hc (T.sideInterior_subset_side s hs)
  rw [bounce_fst, bounce_snd, reflectAt_of_mem_sideInterior hs, Billiard.coe_directionReflection,
    ← hline, Billiard.im_conj_sideReflection_mul_sideReflection, im_conj_hitPoint_sub_mul]

/-- **A trajectory hitting the relative interior of a side has nonzero angular momentum about
every other point `c` of that side**: its line does not pass through `c`, since the incoming
direction is not parallel to the side. -/
theorem PointsInward.im_conj_sub_mul_ne_zero {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    {s : T.Side} {c : ℂ} (hc : c ∈ T.side s) (hs : T.hitPoint q.1 q.2 ∈ T.sideInterior s)
    (hcy : T.hitPoint q.1 q.2 ≠ c) :
    (conj (q.1 - c) * q.2).im ≠ 0 := by
  intro h0
  set w := T.hitPoint q.1 q.2 - c with hw_def
  have hw : w ≠ 0 := sub_ne_zero.2 hcy
  have hdw : (conj (s.direction : ℂ) * w).im = 0 := by
    rw [hw_def, ← sideHeight_def]
    exact sideHeight_eq_zero_of_mem_side hc (T.sideInterior_subset_side s hs)
  have hwv : (conj w * q.2).im = 0 := by rw [hw_def, im_conj_hitPoint_sub_mul, h0]
  -- Both `d` and `v` are real multiples of `w / |w|`, so `conj d · v · |w|² = (conj d · w)
  -- (conj w · v)` is real.
  have key : conj (s.direction : ℂ) * q.2 * (Complex.normSq w : ℂ) =
      (conj (s.direction : ℂ) * w) * (conj w * q.2) := by
    rw [← Complex.mul_conj]
    ring
  have him := congrArg Complex.im key
  rw [Complex.im_mul_ofReal, Complex.mul_im (conj (s.direction : ℂ) * w), hdw, hwv, mul_zero,
    zero_mul, add_zero] at him
  exact h.im_conj_direction_mul_ne_zero hs
    ((mul_eq_zero.1 him).resolve_right (Complex.normSq_pos.2 hw).ne')

/-- **A billiard trajectory that never reaches a vertex makes finitely many reflections in bounded
time**: its collision times tend to infinity. -/
theorem PointsInward.tendsto_collisionTime_atTop {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    (hv : ∀ n, (T.collisionState q (n + 1)).1 ∉ T.vertexSet) :
    Tendsto (T.collisionTime q) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone' (monotone_collisionTime q) fun hB => ?_
  have hin (n : ℕ) := h.pointsInward_collisionState (n := n) fun k _ => hv k
  -- Otherwise the collision points converge to a vertex `c`.
  obtain ⟨c, hc, hlim⟩ := h.exists_mem_vertexSet_tendsto_collisionState hv hB
  set x : ℕ → ℂ := fun n => (T.collisionState q n).1
  -- The angular momentum about `c` of the `n`-th collision state.
  set m : ℕ → ℝ := fun n => (conj (x n - c) * (T.collisionState q n).2).im with hm
  obtain ⟨r, hr, hrf⟩ := T.exists_ball_inter_frontier_subset_biUnion_side c
  obtain ⟨N, hN⟩ := (hlim.eventually (ball_mem_nhds c hr)).exists_forall_of_atTop
  -- From the `N`-th state on, every collision point lies in the relative interior of a side
  -- through `c`.
  have hside (n : ℕ) (hn : N ≤ n) : ∃ s, c ∈ T.side s ∧
      T.hitPoint (T.collisionState q n).1 (T.collisionState q n).2 ∈ T.sideInterior s := by
    have hx : x (n + 1) ∈ ball c r ∩ frontier T.carrier :=
      ⟨hN _ (by omega), h.collisionState_succ_mem_frontier fun k _ => hv k⟩
    obtain ⟨s, hcs, hxs⟩ := mem_iUnion₂.1 (hrf hx)
    refine ⟨s, hcs, ?_⟩
    rw [← bounce_fst, ← collisionState_succ, sideInterior_eq_side_sdiff_vertexSet]
    exact ⟨hxs, hv n⟩
  -- So from then on the angular momentum only changes sign.
  have habs (n : ℕ) (hn : N ≤ n) : |m n| = |m N| := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      obtain ⟨s, hcs, hs⟩ := hside n hn
      rw [← ih, hm]
      dsimp only [x]
      rw [collisionState_succ, im_conj_sub_mul_bounce hcs hs, abs_neg]
  -- It is bounded by the distance to `c`, which tends to `0`; so it vanishes.
  have hle (n : ℕ) : |m n| ≤ ‖x n - c‖ :=
    (Complex.abs_im_le_norm _).trans
      (by rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one])
  have h0 : m N = 0 := abs_nonpos_iff.1 <|
    ge_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      (eventually_atTop.2 ⟨N, fun n hn => (habs n hn).symm.le.trans (hle n)⟩)
  obtain ⟨s, hcs, hs⟩ := hside N le_rfl
  refine (hin N).im_conj_sub_mul_ne_zero hcs hs (fun hxc => hv N ?_) h0
  rwa [collisionState_succ, bounce_fst, hxc]

/-- **Finitely many reflections on a bounded interval.** If the trajectory of an inward state
reaches no vertex up to time `t`, it makes finitely many collisions up to time `t`. -/
theorem PointsInward.finite_setOf_collisionTime_le {q : ℂ × Circle} (h : T.PointsInward q.1 q.2)
    {t : ℝ}
    (hv : ∀ n, T.collisionTime q (n + 1) ≤ t → (T.collisionState q (n + 1)).1 ∉ T.vertexSet) :
    {n | T.collisionTime q n ≤ t}.Finite := by
  by_contra hinf
  -- Infinitely many collisions up to time `t` would make all collision times at most `t`.
  have hall (n : ℕ) : T.collisionTime q n ≤ t := by
    obtain ⟨m, hm, hnm⟩ := Set.Infinite.exists_gt hinf n
    exact (monotone_collisionTime q hnm.le).trans hm
  obtain ⟨n, hn⟩ :=
    ((h.tendsto_collisionTime_atTop fun n => hv n (hall _)).eventually_gt_atTop t).exists
  exact (hall n).not_gt hn

/-- **The reflection count before a vertex.** If the trajectory of an inward state reaches no
vertex up to time `t ≥ 0`, then `t` lies between the collision time of index
`reflectionCount q t` and the next one, so `TauCeti.PolygonalTable.trajectory q t` is the billiard
trajectory at time `t` (`TauCeti.PolygonalTable.trajectory_eq`). -/
theorem PointsInward.mem_Ico_collisionTime_reflectionCount {q : ℂ × Circle}
    (h : T.PointsInward q.1 q.2) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ n, T.collisionTime q (n + 1) ≤ t → (T.collisionState q (n + 1)).1 ∉ T.vertexSet) :
    t ∈ Ico (T.collisionTime q (T.reflectionCount q t))
      (T.collisionTime q (T.reflectionCount q t + 1)) := by
  have hB := (h.finite_setOf_collisionTime_le hv).bddAbove
  rw [reflectionCount_def]
  refine ⟨Nat.sSup_mem ⟨0, by simpa using ht⟩ hB, lt_of_not_ge fun hle => ?_⟩
  exact (Nat.lt_succ_self _).not_ge (le_csSup hB hle)

end PolygonalTable

end TauCeti
