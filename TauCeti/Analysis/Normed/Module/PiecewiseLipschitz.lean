/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Topology.Frontier

/-!
# Gluing locally Lipschitz functions along a frontier

Let `s` be a subset of a real normed space. If `f` is locally Lipschitz on the closure of `s`, `g`
is locally Lipschitz on the closure of the complement of `s`, and the two agree on the frontier of
`s`, then the function equal to `f` on `s` and to `g` off `s` is locally Lipschitz. The segment
joining a point of `s` to a point outside `s` meets the frontier, and the two increments add up
along it.

## Main statements

* `LocallyLipschitzOn.exists_lipschitzOnWith_inter_of_isClosed`: a locally Lipschitz function on a
  closed set is Lipschitz on it near every point of the space.
* `LipschitzOnWith.piecewise_of_convex`: the gluing on a convex set, with an explicit constant.
* `LocallyLipschitzOn.piecewise_of_eqOn_frontier`: the local statement on the whole space.
-/

public section

open Metric Set Topology
open scoped NNReal

/-- A function that is locally Lipschitz on a closed set is Lipschitz on the part of that set near
any point of the space. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_inter_of_isClosed {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {s : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn s f) (hs : IsClosed s) (x : X) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f (t ∩ s) := by
  by_cases hx : x ∈ s
  · obtain ⟨K, t, ht, hK⟩ := hf hx
    obtain ⟨u, hu, hut⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
    exact ⟨K, u, hu, hK.mono hut⟩
  · exact ⟨0, sᶜ, hs.isOpen_compl.mem_nhds hx, by simp⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace F]
  {s t : Set E} {f g : E → F}

/-- **Gluing Lipschitz functions on a convex set.** If `f` is `K`-Lipschitz on the part of the
convex set `t` in the closure of `s`, `g` is `K`-Lipschitz on the part of `t` in the closure of the
complement of `s`, and `f = g` on the frontier of `s`, then the function equal to `f` on `s` and to
`g` off `s` is `K`-Lipschitz on `t`. -/
theorem LipschitzOnWith.piecewise_of_convex [∀ x, Decidable (x ∈ s)] {K : ℝ≥0}
    (hf : LipschitzOnWith K f (t ∩ closure s)) (hg : LipschitzOnWith K g (t ∩ closure sᶜ))
    (ht : Convex ℝ t) (h : EqOn f g (frontier s)) : LipschitzOnWith K (s.piecewise f g) t := by
  -- The case of a point of `s` and a point outside `s`.
  have key : ∀ x ∈ t, x ∈ s → ∀ y ∈ t, y ∉ s → edist (f x) (g y) ≤ K * edist x y := by
    intro x hx hxs y hy hys
    obtain ⟨z, hz, hzs⟩ := (convex_segment x y).isPreconnected.inter_frontier_nonempty
      ⟨x, left_mem_segment ℝ x y, hxs⟩ ⟨y, right_mem_segment ℝ x y, hys⟩
    have hzt := ht.segment_subset hx hy hz
    have hz' := hzs
    rw [frontier_eq_closure_inter_closure] at hz'
    have hadd : edist x z + edist z y = edist x y := by
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      exact congrArg ENNReal.ofReal (dist_add_dist_of_mem_segment hz)
    calc edist (f x) (g y) ≤ edist (f x) (f z) + edist (g z) (g y) := by
          rw [← h hzs]; exact edist_triangle _ _ _
      _ ≤ K * edist x z + K * edist z y :=
          add_le_add (hf ⟨hx, subset_closure hxs⟩ ⟨hzt, hz'.1⟩)
            (hg ⟨hzt, hz'.2⟩ ⟨hy, subset_closure hys⟩)
      _ = K * edist x y := by
          rw [← mul_add, hadd]
  intro x hx y hy
  by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s
  · simpa [hxs, hys] using hf ⟨hx, subset_closure hxs⟩ ⟨hy, subset_closure hys⟩
  · simpa [hxs, hys] using key x hx hxs y hy hys
  · simpa [hxs, hys, edist_comm] using key y hy hys x hx hxs
  · simpa [hxs, hys] using hg ⟨hx, subset_closure hxs⟩ ⟨hy, subset_closure hys⟩

/-- **Gluing locally Lipschitz functions along a frontier.** If `f` is locally Lipschitz on the
closure of `s`, `g` is locally Lipschitz on the closure of the complement of `s`, and `f = g` on
the frontier of `s`, then the function equal to `f` on `s` and to `g` off `s` is locally
Lipschitz. -/
theorem LocallyLipschitzOn.piecewise_of_eqOn_frontier [∀ x, Decidable (x ∈ s)]
    (hf : LocallyLipschitzOn (closure s) f) (hg : LocallyLipschitzOn (closure sᶜ) g)
    (h : EqOn f g (frontier s)) : LocallyLipschitz (s.piecewise f g) := by
  intro x
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith_inter_of_isClosed isClosed_closure x
  obtain ⟨L, u, hu, hL⟩ := hg.exists_lipschitzOnWith_inter_of_isClosed isClosed_closure x
  obtain ⟨ε, hε, hεtu⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hu)
  exact ⟨max K L, ball x ε, ball_mem_nhds x hε, .piecewise_of_convex
    ((hK.mono (inter_subset_inter_left _ (hεtu.trans inter_subset_left))).weaken (le_max_left _ _))
    ((hL.mono (inter_subset_inter_left _ (hεtu.trans inter_subset_right))).weaken
      (le_max_right _ _)) (convex_ball x ε) h⟩
