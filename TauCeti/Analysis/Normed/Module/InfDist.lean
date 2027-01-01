/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Frontier

/-!
# Corkscrew balls and distances to submodules, spheres and complements of balls

An interior corkscrew condition on the frontier of a set gives balls of controlled size
throughout its closure.

For a bounded set `K` and a submodule `W`, the distances `infDist v W` with `v ∈ K` are bounded,
since each is at most `‖v‖`, so each of them is at most their supremum over `K`
(`Bornology.IsBounded.infDist_le_iSup_infDist`).

In a nontrivial real normed space, the distance from `x` to the complement of `ball c r` is
`r - dist x c`, or `0` if this is negative (`TauCeti.infEDist_compl_ball`), and the distance from
`x` to the sphere of radius `r ≥ 0` around `c` is `|dist x c - r|` (`TauCeti.infEDist_sphere`).

## Main results

* `TauCeti.exists_ball_subset_inter_ball_of_mem_closure`: if every ball of radius `ρ ≤ R` centred
  on `frontier s` contains a ball of radius `c ρ` in `s`, with `c ≤ 1`, then every ball of radius
  `r ≤ 2 R` centred in `closure s` contains a ball of radius `c r / 2` in `s`. This carries an
  interior corkscrew condition from the frontier of a domain to all points of its closure.
* `Bornology.IsBounded.infDist_le_iSup_infDist`: the distance of a point of a bounded set `K` to a
  submodule is at most the supremum of these distances over `K`.
* `TauCeti.infEDist_compl_ball`: the distance to the complement of a ball.
* `Real.infEDist_compl_Ioo`: the distance to the complement of an open interval of `ℝ`.
* `TauCeti.exists_mem_sphere_dist_eq`, `TauCeti.infEDist_sphere`: a nearest point on a sphere, and
  the distance to the sphere.
-/

public section

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

/-- **Corkscrew balls away from the frontier.** Let `s` be a set in a real seminormed space such
that every ball `B(y, ρ)` centred on its frontier, with `0 < ρ ≤ R`, contains a ball of radius
`c ρ` lying in `s`, where `c ≤ 1`. Then every ball `B(x, r)` centred in the closure of `s`, with
`0 < r ≤ 2 R`, contains a ball of radius `c r / 2` lying in `s`. -/
theorem exists_ball_subset_inter_ball_of_mem_closure {c R : ℝ} (hc : c ≤ 1)
    (hs : ∀ y ∈ frontier s, ∀ ρ, 0 < ρ → ρ ≤ R → ∃ w, ball w (c * ρ) ⊆ ball y ρ ∩ s)
    (hx : x ∈ closure s) {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ∃ w, ball w (c / 2 * r) ⊆ ball x r ∩ s := by
  by_cases hsub : ball x (r / 2) ⊆ s
  · -- The ball `B(x, r / 2)` lies in `s`.
    have hball : ball x (c / 2 * r) ⊆ ball x (r / 2) := ball_subset_ball (by nlinarith)
    exact ⟨x, fun v hv => ⟨ball_subset_ball (by linarith) (hball hv), hsub (hball hv)⟩⟩
  · -- A frontier point `y` within `r / 2` of `x`, and the ball at `y` of scale `r / 2`.
    obtain ⟨u, hus, hux⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
    obtain ⟨y, hyx, hy⟩ := (convex_ball x (r / 2)).isPreconnected.inter_frontier_nonempty
      ⟨u, by rwa [mem_ball, dist_comm], hus⟩ (not_subset.1 hsub)
    obtain ⟨w, hw⟩ := hs y hy (r / 2) (half_pos hr) (by linarith)
    refine ⟨w, fun v hv => ?_⟩
    rw [show c / 2 * r = c * (r / 2) by ring] at hv
    obtain ⟨hvy, hvs⟩ := hw hv
    refine ⟨?_, hvs⟩
    rw [mem_ball] at hvy hyx ⊢
    linarith [dist_triangle v y x]

/-- The distance of a point of a bounded set `K` to a submodule `W` is at most the largest such
distance over `K`. -/
theorem _root_.Bornology.IsBounded.infDist_le_iSup_infDist {F 𝕜 : Type*}
    [SeminormedAddCommGroup F] [Semiring 𝕜] [Module 𝕜 F] {K : Set F} (hK : Bornology.IsBounded K)
    {v : F} (hv : v ∈ K) (W : Submodule 𝕜 F) :
    infDist v (W : Set F) ≤ ⨆ w : K, infDist (w : F) (W : Set F) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  refine le_ciSup (f := fun w : K ↦ infDist (w : F) (W : Set F)) ⟨C, ?_⟩ ⟨v, hv⟩
  rintro _ ⟨w, rfl⟩
  exact (infDist_le_norm_of_zero_mem W.zero_mem _).trans (hC w w.prop)

/-- In a nontrivial real normed space, the distance from `x` to the complement of the ball of
centre `c` and radius `r` is `r - dist x c`, or `0` if this is negative. In the zero space the
complement of a ball of positive radius is empty, and the distance to it is `∞`. -/
@[simp]
theorem infEDist_compl_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (x c : F) (r : ℝ) : infEDist x (ball c r)ᶜ = ENNReal.ofReal (r - dist x c) := by
  refine le_antisymm (le_of_forall_lt fun a ha ↦ ?_) (le_infEDist.2 fun y hy ↦ ?_)
  · -- For `a < b < infEDist x (ball c r)ᶜ`, the ball of radius `b` about `x` lies in `ball c r`.
    obtain ⟨b, hab, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    lift a to NNReal using hab.ne_top
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hsub : ball x b ⊆ ball c r := by
      rw [← disjoint_compl_right_iff_subset]
      refine (disjoint_closedEBall_of_lt_infEDist hb).mono_left ?_
      rw [Metric.closedEBall_coe]
      exact ball_subset_closedBall
    have := (ball_subset_ball_iff (a.coe_nonneg.trans_lt hab')).1 hsub
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.coe_nonneg]
    linarith
  · rw [edist_dist]
    have hy' : r ≤ dist y c := by simpa using hy
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle_left y c x])

/-- The distance from `x` to the complement of the interval `(a, b)` is `min (x - a) (b - x)`, or
`0` if this is negative. -/
@[simp]
theorem _root_.Real.infEDist_compl_Ioo (x a b : ℝ) :
    infEDist x (Ioo a b)ᶜ = ENNReal.ofReal (min (x - a) (b - x)) := by
  rw [Real.Ioo_eq_ball, infEDist_compl_ball, Real.dist_eq]
  grind

/-- In a nontrivial real normed space, every point `x` has a nearest point on the sphere of radius
`r ≥ 0` around `c`, at distance `|dist x c - r|`. -/
theorem exists_mem_sphere_dist_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (x c : F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p ∈ sphere c r, dist x p = |dist x c - r| := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : F) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  -- Take the point of the sphere in the direction `v` of `x - c`.
  set v : F := (sphereDirection e (x - c) : F)
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere (sphereDirection e (x - c))
  have hx : x - (c + r • v) = (‖x - c‖ - r) • v := by
    rw [sub_smul, norm_smul_sphereDirection, sub_sub]
  refine ⟨c + r • v, by simp [norm_smul, hv, abs_of_nonneg hr], ?_⟩
  rw [dist_eq_norm, hx, norm_smul, hv, mul_one, Real.norm_eq_abs, dist_eq_norm]

/-- In a nontrivial real normed space, the distance from `x` to the sphere of radius `r ≥ 0` around
`c` is `|dist x c - r|`. -/
@[simp]
theorem infEDist_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (x c : F) {r : ℝ} (hr : 0 ≤ r) :
    infEDist x (sphere c r) = ENNReal.ofReal |dist x c - r| := by
  refine le_antisymm ?_ (le_infEDist.mpr fun a ha ↦ ?_)
  · obtain ⟨p, hp, hxp⟩ := exists_mem_sphere_dist_eq x c hr
    exact (infEDist_le_edist_of_mem hp).trans_eq (by rw [edist_dist, hxp])
  · rw [edist_dist, ← mem_sphere.mp ha]
    exact ENNReal.ofReal_le_ofReal (abs_dist_sub_le x a c)

end TauCeti
