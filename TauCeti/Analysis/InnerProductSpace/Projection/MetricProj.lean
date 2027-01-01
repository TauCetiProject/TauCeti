/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Normed.Group.FirmlyNonexpansive
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Topology.MetricSpace.Reach

import TauCeti.Analysis.InnerProductSpace.FirmlyNonexpansive
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# The metric projection onto a set

The metric projection `TauCeti.metricProj s x` sends a point `x` of a normed group to a point of
`s` nearest to `x`, that is a point `y ∈ s` with `‖x - y‖ = Metric.infDist x s`, chosen when
one exists, and to the junk value `0` otherwise. It is a total function on every set, which lets
recursions such as projected gradient methods be written without carrying membership proofs.

In a real inner product space a nonempty complete convex set `K` has a nearest point to every
`x`, so `metricProj K x ∈ K`, and it is characterized by the variational inequality
`⟪x - metricProj K x, u - metricProj K x⟫ ≤ 0` for `u ∈ K`. Expanding `‖x - u‖ ^ 2` around
`metricProj K x` turns this into the projection inequality

`‖metricProj K x - u‖ ^ 2 + ‖x - metricProj K x‖ ^ 2 ≤ ‖x - u‖ ^ 2`,

which says that projecting onto `K` brings a point closer to every point of `K`, with a gain of
at least the squared distance moved. It is the step that controls the iterates of projected and
online gradient descent.

Comparing the variational inequalities at two points shows that the metric projection onto a
complete convex set is firmly nonexpansive,

`‖metricProj K x - metricProj K y‖ ^ 2 ≤ ⟪x - y, metricProj K x - metricProj K y⟫`,

hence `1`-Lipschitz. This is the property of the projection, and more generally of proximal maps,
on which the convergence of projected and proximal gradient methods rests. The variational
inequality alone, without completeness or convexity, already identifies the projection, which
computes it onto a closed ball and onto a subspace with an orthogonal projection.

## Main definitions

* `TauCeti.metricProj s x`: a point of `s` nearest to `x` when one exists, and `0` otherwise.

## Main results

* `TauCeti.metricProj_mem_of_exists`, `TauCeti.norm_sub_metricProj_of_exists`: when a nearest
  point exists, `metricProj s x` is one.
* `TauCeti.metricProj_eq_self_of_mem`: points of `s` project to themselves.
* `TauCeti.metricProj_eq_self_iff_of_exists`, `TauCeti.metricProj_metricProj_of_exists`: when a
  nearest point to `x` exists, `x` is fixed exactly when `x ∈ s`, and `metricProj s x` is fixed.
* `IsClosed.metricProj_mem_nearestPoints`: in a proper space, the projection onto
  any nonempty closed set selects a nearest point.
* `TauCeti.metricProj_mem`, `TauCeti.norm_sub_metricProj`: the metric projection onto a nonempty
  complete convex set is a nearest point of the set.
* `TauCeti.exists_norm_sub_eq_infDist_of_isComplete`: a nonempty complete convex set in a real
  inner product space has a nearest point to every point.
* `TauCeti.inner_sub_sub_nonpos_of_norm_sub_eq_infDist`,
  `TauCeti.inner_sub_metricProj_sub_metricProj_nonpos`: the variational inequality, for any
  nearest point and for the metric projection.
* `TauCeti.metricProj_eq_iff`, `TauCeti.eq_metricProj_of_norm_sub_eq_infDist`: the variational
  inequality characterizes the metric projection, which is the unique nearest point.
  In set form this is `TauCeti.nearestPoints_eq_singleton_metricProj`. One direction,
  `TauCeti.metricProj_eq_of_forall_inner_sub_sub_nonpos`, holds for every set, neither complete
  nor convex.
* `TauCeti.metricProj_add_of_forall_add_mem`: the metric projection onto a nonempty complete convex
  set commutes with the translations preserving the set.
* `TauCeti.isMinOn_norm_sub_iff_metricProj_eq`: the metric projection is the unique minimizer
  of the distance to `x`, and `TauCeti.isMinOn_norm_sq_div_two_add_inner_iff`: the metric
  projection of `-w` is the unique minimizer of `y ↦ ‖y‖ ^ 2 / 2 + ⟪w, y⟫`.
* `TauCeti.norm_metricProj_sub_sq_add_norm_sub_metricProj_sq_le`: the projection inequality.
* `TauCeti.norm_metricProj_sub_le`: projecting onto `K` does not increase the distance to points
  of `K`.
* `IsComplete.norm_metricProj_sub_metricProj_sq_le_inner`,
  `IsComplete.firmlyNonexpansiveOn_metricProj`, `IsComplete.lipschitzWith_one_metricProj`: the
  metric projection onto a complete convex set is firmly nonexpansive and `1`-Lipschitz.
* `Set.Nonempty.metricProj_eq_self_iff`: the fixed points of the metric projection onto a
  nonempty complete convex set are the points of the set.
* `IsComplete.metricProj_metricProj`: the metric projection onto a complete convex set, empty or
  not, is idempotent.
* `Submodule.metricProj_eq_starProjection`: onto a subspace of an inner product space over `ℝ`
  or `ℂ` with an orthogonal projection, the metric projection is the orthogonal projection.
* `TauCeti.metricProj_closedBall`: for `0 ≤ r`, the metric projection onto `closedBall c r` is
  the radial retraction `TauCeti.centeredRadialRetraction c r`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex analysis and monotone operator theory in Hilbert
  spaces*, 2nd ed., Springer, 2017, Theorem 3.16 and Proposition 4.16.
* S. Bubeck, *Convex optimization: algorithms and complexity*, Foundations and Trends in Machine
  Learning 8 (2015), Lemma 3.1.
* E. Hazan, *Introduction to online convex optimization*, 2nd ed., MIT Press, 2022, Theorem 2.1.
* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Proposition 2.11.
-/

public section

open Metric
open scoped RealInnerProductSpace

namespace TauCeti

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] {s : Set E} {x : E}

open Classical in
/-- The metric projection onto `s`: a point `y ∈ s` nearest to `x`, that is with
`‖x - y‖ = Metric.infDist x s`, chosen when one exists, and `0` otherwise. -/
noncomputable def metricProj (s : Set E) (x : E) : E :=
  if h : ∃ y ∈ s, ‖x - y‖ = infDist x s then h.choose else 0

private theorem metricProj_spec (h : ∃ y ∈ s, ‖x - y‖ = infDist x s) :
    metricProj s x ∈ s ∧ ‖x - metricProj s x‖ = infDist x s := by
  rw [metricProj, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- When some point of `s` is nearest to `x`, the metric projection of `x` lies in `s`. -/
theorem metricProj_mem_of_exists (h : ∃ y ∈ s, ‖x - y‖ = infDist x s) : metricProj s x ∈ s :=
  (metricProj_spec h).1

/-- When some point of `s` is nearest to `x`, the metric projection of `x` is nearest to `x`. -/
theorem norm_sub_metricProj_of_exists (h : ∃ y ∈ s, ‖x - y‖ = infDist x s) :
    ‖x - metricProj s x‖ = infDist x s :=
  (metricProj_spec h).2

/-- When no point of `s` is nearest to `x`, the metric projection of `x` is the junk value
`0`. -/
theorem metricProj_of_not_exists (h : ¬∃ y ∈ s, ‖x - y‖ = infDist x s) : metricProj s x = 0 := by
  rw [metricProj, dite_eq_right_of_eq_false (eq_false h)]

@[simp]
theorem metricProj_empty (x : E) : metricProj ∅ x = 0 :=
  metricProj_of_not_exists (by simp)

/-- A point of `s` is its own metric projection. -/
@[simp]
theorem metricProj_eq_self_of_mem (hx : x ∈ s) : metricProj s x = x := by
  have h : ∃ y ∈ s, ‖x - y‖ = infDist x s := ⟨x, hx, by simp [infDist_zero_of_mem hx]⟩
  have hdist := norm_sub_metricProj_of_exists h
  rw [infDist_zero_of_mem hx, norm_sub_eq_zero_iff] at hdist
  exact hdist.symm

/-- When some point of `s` is nearest to `x`, `x` is its own metric projection exactly when it lies
in `s`. -/
theorem metricProj_eq_self_iff_of_exists (h : ∃ y ∈ s, ‖x - y‖ = infDist x s) :
    metricProj s x = x ↔ x ∈ s :=
  ⟨fun hx ↦ hx ▸ metricProj_mem_of_exists h, metricProj_eq_self_of_mem⟩

/-- When some point of `s` is nearest to `x`, the metric projection fixes `metricProj s x`. -/
theorem metricProj_metricProj_of_exists (h : ∃ y ∈ s, ‖x - y‖ = infDist x s) :
    metricProj s (metricProj s x) = metricProj s x :=
  metricProj_eq_self_of_mem (metricProj_mem_of_exists h)

/-- In a proper space, the metric projection onto a nonempty closed set selects a nearest
point, even if several points minimize the distance. -/
theorem _root_.IsClosed.metricProj_mem_nearestPoints [ProperSpace E] (hs : IsClosed s)
    (hne : s.Nonempty) (x : E) : metricProj s x ∈ nearestPoints s x := by
  obtain ⟨y, hy, hxy⟩ := hs.exists_infDist_eq_dist hne x
  rw [dist_eq_norm] at hxy
  rw [mem_nearestPoints_iff, dist_eq_norm]
  exact metricProj_spec ⟨y, hy, hxy.symm⟩

end NormedAddCommGroup

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- A nonempty complete convex set in a real inner product space has a point nearest to every
point `x`: some `y ∈ K` has `‖x - y‖ = Metric.infDist x K`. -/
theorem exists_norm_sub_eq_infDist_of_isComplete (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (x : E) : ∃ y ∈ K, ‖x - y‖ = infDist x K := by
  obtain ⟨y, hy, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK x
  exact ⟨y, hy, h.trans infDist_eq_iInf_norm_sub.symm⟩

/-- The metric projection onto a nonempty complete convex set lies in the set. -/
theorem metricProj_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x : E) :
    metricProj K x ∈ K :=
  metricProj_mem_of_exists (exists_norm_sub_eq_infDist_of_isComplete hne hc hK x)

/-- The metric projection onto a nonempty complete convex set is a nearest point of the set. -/
theorem norm_sub_metricProj (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (x : E) :
    ‖x - metricProj K x‖ = infDist x K :=
  norm_sub_metricProj_of_exists (exists_norm_sub_eq_infDist_of_isComplete hne hc hK x)

/-- **The variational inequality of a nearest point.** If `K` is convex and `y ∈ K` is nearest
to `x`, that is `‖x - y‖ = Metric.infDist x K`, then `⟪x - y, z - y⟫ ≤ 0` for every `z ∈ K`. -/
theorem inner_sub_sub_nonpos_of_norm_sub_eq_infDist (hK : Convex ℝ K) {x y : E} (hy : y ∈ K)
    (h : ‖x - y‖ = infDist x K) : ∀ z ∈ K, ⟪x - y, z - y⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK hy).1 (h.trans infDist_eq_iInf_norm_sub)

/-- **The variational inequality of the metric projection.** If `K` is a complete convex set
and `u ∈ K`, then `⟪x - metricProj K x, u - metricProj K x⟫ ≤ 0`: the segment from the
projection to `u` makes a non-acute angle (at least `π / 2`) with the segment from the projection
to `x`. -/
theorem inner_sub_metricProj_sub_metricProj_nonpos (hc : IsComplete K) (hK : Convex ℝ K)
    (x : E) {u : E} (hu : u ∈ K) : ⟪x - metricProj K x, u - metricProj K x⟫ ≤ 0 := by
  have h := exists_norm_sub_eq_infDist_of_isComplete ⟨u, hu⟩ hc hK x
  exact inner_sub_sub_nonpos_of_norm_sub_eq_infDist hK (metricProj_mem_of_exists h)
    (norm_sub_metricProj_of_exists h) u hu

/-- **The variational inequality determines the metric projection.** If `p ∈ K` and
`⟪x - p, z - p⟫ ≤ 0` for every `z ∈ K`, then `metricProj K x = p`. Neither convexity, nor
completeness, nor closedness of `K` is needed. -/
theorem metricProj_eq_of_forall_inner_sub_sub_nonpos {x p : E} (hp : p ∈ K)
    (hvar : ∀ z ∈ K, ⟪x - p, z - p⟫ ≤ 0) : metricProj K x = p := by
  have hdist : ‖x - p‖ = infDist x K := by
    refine le_antisymm ((le_infDist ⟨p, hp⟩).2 fun z hz ↦ ?_)
      (dist_eq_norm x p ▸ infDist_le_dist_of_mem hp)
    rw [dist_eq_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    linarith [norm_sub_sq_add_norm_sub_sq_le_of_inner_sub_le_zero (hvar z hz),
      sq_nonneg ‖p - z‖]
  have hex : ∃ y ∈ K, ‖x - y‖ = infDist x K := ⟨p, hp, hdist⟩
  have h := norm_sub_sq_add_norm_sub_sq_le_of_inner_sub_le_zero
    (hvar _ (metricProj_mem_of_exists hex))
  rw [norm_sub_metricProj_of_exists hex, ← hdist, add_le_iff_nonpos_left] at h
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))).symm

/-- **The variational characterization of the metric projection.** For a nonempty complete
convex set `K`, `metricProj K x = p` if and only if `p ∈ K` and `⟪x - p, z - p⟫ ≤ 0` for every
`z ∈ K`. -/
theorem metricProj_eq_iff (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) {x p : E} :
    metricProj K x = p ↔ p ∈ K ∧ ∀ z ∈ K, ⟪x - p, z - p⟫ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨metricProj_mem hne hc hK x,
      fun z hz ↦ inner_sub_metricProj_sub_metricProj_nonpos hc hK x hz⟩
  · rintro ⟨hp, hvar⟩
    exact metricProj_eq_of_forall_inner_sub_sub_nonpos hp hvar

/-- Every nearest point of a complete convex set `K` to `x` is the metric projection of `x`. -/
theorem eq_metricProj_of_norm_sub_eq_infDist (hc : IsComplete K) (hK : Convex ℝ K) {x y : E}
    (hy : y ∈ K) (h : ‖x - y‖ = infDist x K) : y = metricProj K x :=
  ((metricProj_eq_iff ⟨y, hy⟩ hc hK).2
    ⟨hy, inner_sub_sub_nonpos_of_norm_sub_eq_infDist hK hy h⟩).symm

/-- **The metric projection commutes with the translations preserving the set.** If the translations
by `v` and `-v` map a nonempty complete convex set `K` into itself, then
`metricProj K (x + v) = metricProj K x + v`. -/
theorem metricProj_add_of_forall_add_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    {v : E} (hv : ∀ y ∈ K, y + v ∈ K) (hv' : ∀ y ∈ K, y - v ∈ K) (x : E) :
    metricProj K (x + v) = metricProj K x + v := by
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos
    (hv _ (metricProj_mem hne hc hK x)) fun z hz ↦ ?_
  rw [add_sub_add_right_eq_sub, sub_add_eq_sub_sub_swap]
  exact inner_sub_metricProj_sub_metricProj_nonpos hc hK x (hv' z hz)

/-- For a nonempty complete convex set the set of nearest points consists of the metric
projection alone. -/
theorem nearestPoints_eq_singleton_metricProj (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (x : E) : nearestPoints K x = {metricProj K x} := by
  rw [Set.eq_singleton_iff_unique_mem]
  simp only [mem_nearestPoints_iff, dist_eq_norm, and_imp]
  exact ⟨metricProj_spec (exists_norm_sub_eq_infDist_of_isComplete hne hc hK x),
    fun _ hy h ↦ eq_metricProj_of_norm_sub_eq_infDist hc hK hy h⟩

/-- For a complete convex set `K` and `p ∈ K`, the point `p` minimizes the distance
`y ↦ ‖x - y‖` to `x` over `K` exactly when it is the metric projection of `x`. -/
theorem isMinOn_norm_sub_iff_metricProj_eq (hc : IsComplete K) (hK : Convex ℝ K) {x p : E}
    (hp : p ∈ K) : IsMinOn (fun y ↦ ‖x - y‖) K p ↔ metricProj K x = p := by
  have h := mem_nearestPoints_iff_forall_dist_le (K := K) (x := x) (y := p)
  rw [nearestPoints_eq_singleton_metricProj ⟨p, hp⟩ hc hK x, Set.mem_singleton_iff,
    and_iff_right hp] at h
  simp_rw [isMinOn_iff, ← dist_eq_norm, ← h, eq_comm]

/-- **Minimizing a quadratic over a convex set.** For a complete convex set `K` and `p ∈ K`, the
point `p` minimizes `y ↦ ‖y‖ ^ 2 / 2 + ⟪w, y⟫` over `K` exactly when it is the metric projection
of `-w`: the quadratic is `‖-w - y‖ ^ 2 / 2` up to a constant. -/
theorem isMinOn_norm_sq_div_two_add_inner_iff (hc : IsComplete K) (hK : Convex ℝ K) (w : E)
    {p : E} (hp : p ∈ K) :
    IsMinOn (fun y ↦ ‖y‖ ^ 2 / 2 + ⟪w, y⟫) K p ↔ metricProj K (-w) = p := by
  have h y : ‖y‖ ^ 2 / 2 + ⟪w, y⟫ = ‖-w - y‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2 := by
    rw [← neg_add', norm_neg, norm_add_sq_real]
    ring
  rw [← isMinOn_norm_sub_iff_metricProj_eq hc hK hp, isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [h, h, sub_le_sub_iff_right, div_le_div_iff_of_pos_right two_pos,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- **The projection inequality.** If `K` is a complete convex set in a real inner product
space and `u ∈ K`, then
`‖metricProj K x - u‖ ^ 2 + ‖x - metricProj K x‖ ^ 2 ≤ ‖x - u‖ ^ 2`. -/
theorem norm_metricProj_sub_sq_add_norm_sub_metricProj_sq_le (hc : IsComplete K)
    (hK : Convex ℝ K) (x : E) {u : E} (hu : u ∈ K) :
    ‖metricProj K x - u‖ ^ 2 + ‖x - metricProj K x‖ ^ 2 ≤ ‖x - u‖ ^ 2 :=
  norm_sub_sq_add_norm_sub_sq_le_of_inner_sub_le_zero
    (inner_sub_metricProj_sub_metricProj_nonpos hc hK x hu)

/-- **Projecting onto a complete convex set does not increase the distance to its points.** If
`u ∈ K`, then `‖metricProj K x - u‖ ≤ ‖x - u‖`. -/
theorem norm_metricProj_sub_le (hc : IsComplete K) (hK : Convex ℝ K) (x : E) {u : E}
    (hu : u ∈ K) : ‖metricProj K x - u‖ ≤ ‖x - u‖ := by
  have h := norm_metricProj_sub_sq_add_norm_sub_metricProj_sq_le hc hK x hu
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [sq_nonneg ‖x - metricProj K x‖]

/-- **The metric projection onto a complete convex set is firmly nonexpansive**, in inner-product
form: `‖metricProj K x - metricProj K y‖ ^ 2 ≤ ⟪x - y, metricProj K x - metricProj K y⟫`. When `K`
is empty both sides vanish. -/
theorem _root_.IsComplete.norm_metricProj_sub_metricProj_sq_le_inner (hc : IsComplete K)
    (hK : Convex ℝ K) (x y : E) :
    ‖metricProj K x - metricProj K y‖ ^ 2 ≤ ⟪x - y, metricProj K x - metricProj K y⟫ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  exact norm_sub_sq_le_inner_of_inner_sub_le_zero
    (inner_sub_metricProj_sub_metricProj_nonpos hc hK x (metricProj_mem hne hc hK y))
    (inner_sub_metricProj_sub_metricProj_nonpos hc hK y (metricProj_mem hne hc hK x))

/-- The metric projection onto a complete convex set is firmly nonexpansive:
`‖metricProj K x - metricProj K y‖ ^ 2 + ‖(x - metricProj K x) - (y - metricProj K y)‖ ^ 2` is
at most `‖x - y‖ ^ 2`. -/
theorem _root_.IsComplete.firmlyNonexpansiveOn_metricProj (hc : IsComplete K) (hK : Convex ℝ K) :
    FirmlyNonexpansiveOn (metricProj K) Set.univ :=
  (FirmlyNonexpansiveOn.iff_norm_sub_sq_le_re_inner (𝕜 := ℝ) _ _).2 fun x _ y _ ↦ by
    simpa using hc.norm_metricProj_sub_metricProj_sq_le_inner hK x y

/-- The metric projection onto a complete convex set is `1`-Lipschitz. -/
theorem _root_.IsComplete.lipschitzWith_one_metricProj (hc : IsComplete K) (hK : Convex ℝ K) :
    LipschitzWith 1 (metricProj K) :=
  lipschitzOnWith_univ.1 (hc.firmlyNonexpansiveOn_metricProj hK).lipschitzOnWith_one

/-- The fixed points of the metric projection onto a nonempty complete convex set `K` are the
points of `K`. For a general set, see `TauCeti.metricProj_eq_self_iff_of_exists`. -/
@[simp]
theorem _root_.Set.Nonempty.metricProj_eq_self_iff (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) {x : E} : metricProj K x = x ↔ x ∈ K :=
  metricProj_eq_self_iff_of_exists (exists_norm_sub_eq_infDist_of_isComplete hne hc hK x)

/-- The metric projection onto a complete convex set is idempotent, also when the set is empty.
For a general set, see `TauCeti.metricProj_metricProj_of_exists`. -/
@[simp]
theorem _root_.IsComplete.metricProj_metricProj (hc : IsComplete K) (hK : Convex ℝ K) (x : E) :
    metricProj K (metricProj K x) = metricProj K x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  exact metricProj_metricProj_of_exists (exists_norm_sub_eq_infDist_of_isComplete hne hc hK x)

/-- **The metric projection onto a closed ball** is the radial retraction onto it: for `0 ≤ r`,
`metricProj (closedBall c r) x = TauCeti.centeredRadialRetraction c r x`, which is `x` inside the
ball and the point of the sphere on the ray from `c` through `x` outside it. Explicitly,
`max ‖x - c‖ r • (metricProj (closedBall c r) x - c) = r • (x - c)`, by
`TauCeti.max_norm_smul_radialRetraction`. -/
theorem metricProj_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    metricProj (closedBall c r) x = centeredRadialRetraction c r x := by
  have hp := centeredRadialRetraction_mem_closedBall (x₀ := c) hr x
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos hp
    (((convex_closedBall c r).isMinOn_norm_sub_iff_real_inner_le_zero hp).1
      (isMinOn_iff.2 fun z hz ↦ ?_))
  rw [centeredRadialRetraction_def, ← sub_sub, norm_sub_radialRetraction hr]
  rw [mem_closedBall_iff_norm] at hz
  exact max_le (by linarith [norm_sub_le_norm_sub_add_norm_sub x z c]) (norm_nonneg _)

end InnerProductSpace

section RCLike

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The metric projection onto a subspace `U` with an orthogonal projection, for instance a
complete subspace, is the orthogonal projection `U.starProjection`. The scalars may be `ℝ` or
`ℂ`, or any `RCLike` field. -/
@[simp]
theorem _root_.Submodule.metricProj_eq_starProjection (U : Submodule 𝕜 F)
    [U.HasOrthogonalProjection] (x : F) : metricProj (U : Set F) x = U.starProjection x := by
  let := InnerProductSpace.rclikeToReal 𝕜 F
  refine metricProj_eq_of_forall_inner_sub_sub_nonpos (U.starProjection_apply_mem x)
    fun z hz ↦ ?_
  rw [real_inner_eq_re_inner 𝕜, Submodule.inner_left_of_mem_orthogonal
    (U.sub_mem hz (U.starProjection_apply_mem x)) (U.sub_starProjection_mem_orthogonal x),
    map_zero]

end RCLike

end TauCeti
