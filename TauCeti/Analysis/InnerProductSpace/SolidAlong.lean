/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.HalfSpace
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# Sets which are solid along a vector

Let `c` be a point and `e` a unit vector of a real inner product space. A set `Y` is *solid along
`e`*, with respect to `c`, if it contains the segment from each of its points to the projection of
the point on the hyperplane through `c` orthogonal to `e`. So the coordinate `t = ⟪e, x - c⟫` of a
point `x` of `Y` can be moved towards `0` without leaving `Y`.

In `ℝⁿ`, a solid set for the product order (`IsSolid`) is solid along all the vectors of the
standard basis, with respect to `0`. The converse fails, because here a coordinate cannot change its
sign: the interval `[0, 1)` in `ℝ` is solid along `1`, but it does not contain `-1/2`.

## Main declarations

* `TauCeti.IsSolidAlong`: the definition, for any vector `e`.
* `TauCeti.IsSolidAlong.add_smul_mem`: the coordinate `t` can be moved to any `s ∈ [0, t]`.
* `TauCeti.isSolidAlong_ball`: balls centred at `c` are solid.
* `TauCeti.isSolidAlong_affineOpenHalfSpace` and
  `TauCeti.isSolidAlong_affineOpenHalfSpace_of_inner_eq_zero`: the half-spaces
  `{x | r < ⟪e, x - c⟫}`, for `r < 0`, and `{x | r < ⟪f, x - c⟫}`, for `f` orthogonal to `e`, are
  solid along `e`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {c e f x : E} {r : ℝ}
  {Y Y' : Set E}

/-- `Y` contains the segment from each of its points `x` to `x - ⟪e, x - c⟫ e`. If `e` is a unit
vector, this is the projection of `x` on the hyperplane through `c` orthogonal to `e`. -/
def IsSolidAlong (c e : E) (Y : Set E) : Prop :=
  ∀ x ∈ Y, ∀ θ ∈ Icc (0 : ℝ) 1, x - (θ * ⟪e, x - c⟫) • e ∈ Y

theorem isSolidAlong_iff :
    IsSolidAlong c e Y ↔ ∀ x ∈ Y, ∀ θ ∈ Icc (0 : ℝ) 1, x - (θ * ⟪e, x - c⟫) • e ∈ Y :=
  Iff.rfl

/-- A set which is solid along `e` is solid along `-e`. -/
theorem IsSolidAlong.neg (h : IsSolidAlong c e Y) : IsSolidAlong c (-e) Y :=
  fun x hx θ hθ => by simpa using h x hx θ hθ

/-- The intersection of two sets which are solid along `e` is solid along `e`. -/
theorem IsSolidAlong.inter (h : IsSolidAlong c e Y) (h' : IsSolidAlong c e Y') :
    IsSolidAlong c e (Y ∩ Y') :=
  fun x hx θ hθ => ⟨h x hx.1 θ hθ, h' x hx.2 θ hθ⟩

/-- A solid set contains the points obtained by moving the coordinate `t = ⟪e, x - c⟫` of one of its
points `x` to some `s ∈ [0, t]`. -/
theorem IsSolidAlong.add_smul_mem (hY : IsSolidAlong c e Y) (hx : x ∈ Y) {s : ℝ}
    (h₁ : 0 ≤ s) (h₂ : s ≤ ⟪e, x - c⟫) : x + (s - ⟪e, x - c⟫) • e ∈ Y := by
  rcases (h₁.trans h₂).eq_or_lt with h₀ | h₀
  · rwa [h₂.antisymm (h₀ ▸ h₁), sub_self, zero_smul, add_zero]
  have h := hY x hx ((⟪e, x - c⟫ - s) / ⟪e, x - c⟫)
    ⟨div_nonneg (sub_nonneg.2 h₂) h₀.le, (div_le_one h₀).2 (by linarith)⟩
  rwa [div_mul_cancel₀ _ h₀.ne', sub_eq_add_neg, ← neg_smul, neg_sub] at h

/-- For `‖e‖ ≤ 1`, a ball centred at `c` is solid along `e`. -/
theorem isSolidAlong_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}
    (he : ‖e‖ ≤ 1) (c : E) (R : ℝ) :
    IsSolidAlong c e (Metric.ball c R) := fun x hx θ hθ => by
  have hy : x - ⟪e, x - c⟫ • e ∈ Metric.ball c R := by
    refine mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx))
    rw [sub_right_comm, real_inner_comm]
    exact norm_sub_inner_smul_le (x - c) he
  have h := (convex_ball c R).add_smul_sub_mem hx hy hθ
  rwa [sub_sub_cancel_left, smul_neg, smul_smul, ← sub_eq_add_neg] at h

/-- A half-space `{x | r < ⟪f, x - c⟫}` is solid along the vectors orthogonal to `f`. -/
theorem isSolidAlong_affineOpenHalfSpace_of_inner_eq_zero (hfe : ⟪f, e⟫ = 0) (c : E) (r : ℝ) :
    IsSolidAlong c e (affineOpenHalfSpace c f r : Set E) := fun x hx θ _ => by
  rw [SetLike.mem_coe, mem_affineOpenHalfSpace] at hx ⊢
  rwa [sub_right_comm, inner_sub_right, inner_smul_right, hfe, mul_zero, sub_zero]

/-- For `‖e‖ ≤ 1` and `r < 0`, the half-space `{x | r < ⟪e, x - c⟫}` is solid along `e`. -/
theorem isSolidAlong_affineOpenHalfSpace (he : ‖e‖ ≤ 1) (c : E) (hr : r < 0) :
    IsSolidAlong c e (affineOpenHalfSpace c e r : Set E) := fun x hx θ hθ => by
  rw [SetLike.mem_coe, mem_affineOpenHalfSpace] at hx ⊢
  rw [sub_right_comm, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h₁ : θ * ‖e‖ ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hθ.2).trans (pow_le_one₀ (norm_nonneg e) he)
  have h₂ : 0 ≤ θ * ‖e‖ ^ 2 := mul_nonneg hθ.1 (by positivity)
  rcases le_or_gt ⟪e, x - c⟫ 0 with h₀ | h₀ <;> nlinarith

end TauCeti
