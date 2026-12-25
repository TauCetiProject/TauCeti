/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Smooth maps off a ball

A map that is `C^n` at every point off a closed ball, for instance one with a singularity at the
centre such as `z ↦ (z - c)⁻¹`, agrees off any larger open ball with a map that is `C^n` on the
whole space (`TauCeti.exists_contDiff_eqOn_compl_ball`). The global map is the product with
`1 - b` for a bump function `b` equal to `1` near the smaller closed ball and vanishing off the
larger open ball. This turns integration by parts on the complement of a ball into integration by
parts on the whole space, where no boundary term appears.
-/

public section

open Metric Filter Set
open scoped Topology

namespace TauCeti

/-- **Cutting off a singularity.** A map `C^n` at every point off the closed ball of radius `r'`
about `c` agrees, off the open ball of radius `r > r'`, with a `C^n` map on the whole space: its
product with `1 - b` for a bump `b` equal to `1` near the smaller closed ball and vanishing off the
larger open ball. -/
theorem exists_contDiff_eqOn_compl_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {g : E → F} {c : E}
    {r r' : ℝ} (hr' : r' < r) (hg : ∀ x ∉ closedBall c r', ContDiffAt ℝ n g x) :
    ∃ G : E → F, ContDiff ℝ n G ∧ EqOn G g (ball c r)ᶜ := by
  rcases le_or_gt r 0 with hr | hr
  · -- the smaller closed ball is empty
    refine ⟨g, contDiff_iff_contDiffAt.2 fun x ↦ hg x ?_, fun _ _ ↦ rfl⟩
    rw [closedBall_eq_empty.2 (hr'.trans_le hr)]
    exact notMem_empty x
  obtain ⟨r'', hr'r'', hr''r⟩ := exists_between (max_lt hr' hr)
  let b : ContDiffBump c := ⟨r'', r, (le_max_right r' 0).trans_lt hr'r'', hr''r⟩
  refine ⟨fun x ↦ (1 - b x) • g x, contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ closedBall c r'
    · -- near the smaller closed ball the product vanishes identically
      have hball : ball c r'' ∈ 𝓝 x := isOpen_ball.mem_nhds
        (mem_ball.2 ((mem_closedBall.1 hx).trans_lt ((le_max_left r' 0).trans_lt hr'r'')))
      have hzero : (fun x ↦ (1 - b x) • g x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hball] with y hy
        simp [b.one_of_mem_closedBall (ball_subset_closedBall hy)]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).smul (hg x hx)
  · simp [b.zero_of_le_dist (show b.rOut ≤ dist x c from not_lt.1 hx)]

end TauCeti
