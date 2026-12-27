/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The closed convex hull of a bounded set as an intersection of balls

In a real Hilbert space, the closed convex hull of a bounded set `s` is the intersection of the
closed balls that contain `s` (`Bornology.IsBounded.closedConvexHull_eq_iInter_closedBall`), and a
point lies in it if and only if it lies in every such ball
(`Bornology.IsBounded.mem_closedConvexHull_iff_forall_closedBall`).

Closed balls are closed and convex, so they contain the closed convex hull. Conversely, a point
`z` outside the closed convex hull is strictly separated from it by a continuous linear
functional, which is `⟪w, ·⟫` for some vector `w`. Its sublevel half-space is approximated on
bounded sets by balls whose centres `z - t w` recede in the direction `-w` as `t → ∞`: the radius is
chosen to put `s` inside the ball and `z` outside it.

This is the form in which convex hulls enter arguments that test against radial functions, such
as the convex hull property of stationary varifolds.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §19, where the convex hull of a compact set is
  used as the intersection of the closed balls containing it.
-/

public section

open Set Metric
open scoped InnerProductSpace

namespace Bornology.IsBounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point outside the closed convex hull of a bounded set lies outside some closed ball that
contains the set. -/
theorem exists_subset_closedBall_notMem {s : Set E} (hs : IsBounded s) {z : E}
    (hz : z ∉ closedConvexHull ℝ s) : ∃ c r, s ⊆ closedBall c r ∧ z ∉ closedBall c r := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨z, -1, empty_subset _, by simp⟩
  -- Separate `z` from the closed convex hull by `⟪w, ·⟫`, with gap `δ > 0` over `s`.
  obtain ⟨f, u, hfs, hfz⟩ :=
    geometric_hahn_banach_closed_point convex_closedConvexHull isClosed_closedConvexHull hz
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫_ℝ = f y := InnerProductSpace.toDual_symm_apply
  set δ := f z - u
  have hδ : 0 < δ := sub_pos.2 hfz
  obtain ⟨D, hD⟩ := hs.subset_closedBall z
  -- The centre `c = z - t w` with `D² ≤ t δ`, and the squared radius `‖z - c‖² - t δ`.
  set t := D ^ 2 / δ + 1
  have ht : 0 < t := by positivity
  have hDt : D ^ 2 ≤ t * δ := by
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
    exact le_add_of_nonneg_right hδ.le
  set c := z - t • w
  set X := ‖z - c‖ ^ 2 - t * δ
  have hsX {y : E} (hy : y ∈ s) : ‖y - c‖ ^ 2 ≤ X := by
    have hyc : y - c = (y - z) + t • w := by simp only [c]; abel
    have hyz : ‖y - z‖ ≤ D := mem_closedBall_iff_norm.1 (hD hy)
    have hinner : ⟪y - z, w⟫_ℝ ≤ -δ := by
      rw [real_inner_comm, hw, map_sub]
      linarith [hfs y (subset_closedConvexHull hy)]
    have hzc : z - c = t • w := by simp only [c]; abel
    rw [hyc, norm_add_sq_real, inner_smul_right]
    simp only [X, hzc]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hyz 2]
  have hX : 0 ≤ X := (sq_nonneg _).trans (hsX hy₀)
  refine ⟨c, √X, fun y hy ↦ ?_, fun hzX ↦ ?_⟩
  · rw [mem_closedBall_iff_norm]
    exact Real.le_sqrt_of_sq_le (hsX hy)
  · have hlt : √X < ‖z - c‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (z - c))]
      exact Real.sqrt_lt_sqrt hX (sub_lt_self _ (mul_pos ht hδ))
    exact hlt.not_ge (mem_closedBall_iff_norm.1 hzX)

/-- A point lies in the closed convex hull of a bounded set if and only if it lies in every closed
ball containing the set, in a real Hilbert space. -/
theorem mem_closedConvexHull_iff_forall_closedBall {s : Set E} (hs : IsBounded s) {z : E} :
    z ∈ closedConvexHull ℝ s ↔ ∀ c r, s ⊆ closedBall c r → z ∈ closedBall c r := by
  refine ⟨fun hz c r h ↦ closedConvexHull_min h (convex_closedBall c r) isClosed_closedBall hz,
    fun hz ↦ ?_⟩
  by_contra hzs
  obtain ⟨c, r, hsc, hzc⟩ := hs.exists_subset_closedBall_notMem hzs
  exact hzc (hz c r hsc)

/-- **The closed convex hull of a bounded set is the intersection of the closed balls containing
it**, in a real Hilbert space. -/
theorem closedConvexHull_eq_iInter_closedBall {s : Set E} (hs : IsBounded s) :
    closedConvexHull ℝ s = ⋂ (c : E) (r : ℝ) (_ : s ⊆ closedBall c r), closedBall c r := by
  ext z
  simp only [hs.mem_closedConvexHull_iff_forall_closedBall, mem_iInter]

end Bornology.IsBounded
