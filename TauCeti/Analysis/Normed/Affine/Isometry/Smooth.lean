/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Analysis.Normed.Affine.Isometry.StrictConvex

/-!
# Smooth isometries on open subsets

A distance-preserving map on an open set is analytic when its target is a strictly
convex real normed space. Translating a ball about each point to the origin
reduces this to linearization on a ball.

Two distance-preserving open parametrizations have analytic transitions on their
overlap when the target model of the transition is strictly convex.

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2 (Case 2).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set
open scoped ContDiff Topology

/-- Near each point of an open set, a distance-preserving map into a strictly convex real
normed space agrees with a translated linear isometry. -/
theorem IsOpen.exists_eventuallyEq_linearIsometry_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ F] {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) {x : E} (hx : x ∈ s) :
    ∃ L : E →ₗᵢ[ℝ] F, f =ᶠ[𝓝 x] fun y ↦ L (y - x) + f x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  let A : E → F := fun v ↦ f (x + v) - f x
  have hmem {v : E} (hv : v ∈ Metric.ball (0 : E) r) : x + v ∈ s := by
    apply hball
    rw [← setOf_sub_mem_ball_eq_ball]
    simpa only [mem_ofPred_eq, add_sub_cancel_left] using hv
  obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometry_eqOn_ball (A := A) hr (by simp [A])
    (fun v hv w hw ↦ by simp only [A, dist_sub_right, hf _ (hmem hv) _ (hmem hw), dist_add_left])
  refine ⟨L, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [← setOf_sub_mem_ball_eq_ball] at hy
  simpa only [A, add_sub_cancel, sub_eq_iff_eq_add] using hL hy

/-- A distance-preserving map from an open subset of a real normed space into a strictly
convex real normed space has every order of differentiability, including analyticity. -/
theorem IsOpen.contDiffOn_of_dist_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ F] {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) {n : ℕ∞ω} :
    ContDiffOn ℝ n f s := by
  intro x hx
  obtain ⟨L, hlocal⟩ := hs.exists_eventuallyEq_linearIsometry_add hf hx
  have hd : ContDiff ℝ n (fun y ↦ L (y - x) + f x) :=
    (L.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact (hd.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt

/-- For extended-distance-preserving open parametrizations `a` and `b`, the transition
`b.symm ∘ a` is analytic on the overlap in the coordinates of `a` when the model of `b`
is strictly convex. The two real normed models may be different. -/
theorem OpenPartialHomeomorph.contDiffOn_trans_symm_of_edist_eq
    {X E F : Type*} [PseudoEMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ F] (a : OpenPartialHomeomorph E X) (b : OpenPartialHomeomorph F X)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, edist (a x) (a y) = edist x y)
    (hb : ∀ x ∈ b.source, ∀ y ∈ b.source, edist (b x) (b y) = edist x y) {n : ℕ∞ω} :
    ContDiffOn ℝ n (a.trans b.symm) (a.trans b.symm).source := by
  refine (a.trans b.symm).open_source.contDiffOn_of_dist_eq ?_
  intro x hx y hy
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hx hy
  have he : edist ((a.trans b.symm) x) ((a.trans b.symm) y) = edist x y := by
    simp only [OpenPartialHomeomorph.trans_apply]
    calc
      edist (b.symm (a x)) (b.symm (a y)) = edist (a x) (a y) := by
        simpa only [b.right_inv hx.2, b.right_inv hy.2] using
          (hb _ (b.map_target hx.2) _ (b.map_target hy.2)).symm
      _ = edist x y := ha x hx.1 y hy.1
  simpa only [dist_edist] using congrArg ENNReal.toReal he
