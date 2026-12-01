/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Gluing a map on the closed ball with a map of the ambient space

Let `u` be a vector-valued `C^m` map on the closed unit ball `Dⁿ` of an `n`-dimensional real inner
product space `E`, with its structure of manifold with boundary, and `e` a `C^m` map on `E` with
which `u` agrees near the boundary sphere. The map of `E` equal to `u` on `Dⁿ` and to `e` outside,
`Function.extend Subtype.val u e`, is then `C^m` (`ContMDiffMap.contDiff_extend_closedBall`): on
the open ball it is `u` read through the inclusion of the open ball, and near every point off the
open ball it equals `e` (`TauCeti.extend_closedBall_eventuallyEq_of_one_le_norm`).
-/

public section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ E = n)]

namespace TauCeti

/-- Off the open unit ball, the map of `E` equal to `u` on the closed unit ball and to `e` outside
agrees with `e` near every point, provided `u` agrees with `e` near the boundary sphere. -/
theorem extend_closedBall_eventuallyEq_of_one_le_norm {Y : Type*}
    {u : closedBall (0 : E) 1 → Y} {e : E → Y}
    (hu : ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u x = e x) {y : E}
    (hy : 1 ≤ ‖y‖) : extend Subtype.val u e =ᶠ[𝓝 y] e := by
  rw [boundary_closedBall, ← frontier_closedBall (0 : E) one_ne_zero] at hu
  refine isClosed_closedBall.extend_subtypeVal_eventuallyEq_of_notMem_interior hu ?_
  rw [interior_closedBall (0 : E) one_ne_zero, mem_ball_zero_iff, not_lt]
  exact hy

end TauCeti

namespace ContMDiffMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ∞ω}

/-- **Gluing along the boundary sphere.** A vector-valued `C^m` map `u` on the closed unit ball
which agrees near the boundary sphere with a `C^m` map `e` of `E` glues with `e` to the `C^m` map
`Function.extend Subtype.val u e` of `E`, equal to `u` on the ball and to `e` outside. -/
theorem contDiff_extend_closedBall (u : C^m⟮𝓡∂ n, closedBall (0 : E) 1; 𝓘(ℝ, F), F⟯) {e : E → F}
    (he : ContDiff ℝ m e)
    (hu : ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)), u x = e x) :
    ContDiff ℝ m (extend Subtype.val u e) := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · -- On the open ball, the ambient reading is `u` composed with the inclusion of the open ball.
    let U : TopologicalSpace.Opens E := ⟨ball 0 1, isOpen_ball⟩
    let ι : C^m⟮𝓘(ℝ, E), U; 𝓡∂ n, closedBall (0 : E) 1⟯ :=
      ⟨fun z ↦ ⟨z, ball_subset_closedBall z.property⟩,
        TauCeti.contMDiff_iff_comp_subtypeVal_closedBall.mpr contMDiff_subtypeVal⟩
    have hon : ContDiffOn ℝ m (extend Subtype.val (u.comp ι) e) (ball 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extend U (u.comp ι) e)
    refine (hon.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy))).congr_of_eventuallyEq
      ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact (Subtype.val_injective.extend_apply u e ⟨z, ball_subset_closedBall hz⟩).trans
      (Subtype.val_injective.extend_apply (u.comp ι) e ⟨z, hz⟩).symm
  · exact he.contDiffAt.congr_of_eventuallyEq
      (TauCeti.extend_closedBall_eventuallyEq_of_one_le_norm hu hy)

end ContMDiffMap
