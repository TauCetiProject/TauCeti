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

/-- A distance-preserving map from an open subset of a real normed space into a strictly
convex real normed space has every order of differentiability, including analyticity. -/
theorem IsOpen.contDiffOn_of_dist_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ F] {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) {n : ℕ∞ω} :
    ContDiffOn ℝ n f s := by
  intro x hx
  obtain ⟨L, hlocal⟩ :=
    TauCeti.exists_eventuallyEq_linearIsometry_add_of_mem_nhds (hs.mem_nhds hx) hf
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
