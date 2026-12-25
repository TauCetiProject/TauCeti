/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Compressions of compact operators to finite-dimensional subspaces

Let `K : X → H` be a compact operator into an inner product space and `D` a dense subset of `H`.
For every `ε > 0` there are finitely many points of `D` such that the orthogonal projection `Π`
onto their span satisfies `‖K - Π K‖ ≤ ε`
(`IsCompactOperator.exists_finset_subset_norm_sub_starProjection_span_comp_le`).

So a compact operator is a norm limit of finite-rank operators `Π K` whose range is spanned by
vectors of a prescribed dense subset. When `D` consists of regular vectors, for instance the
classes of smooth sections in an `L²` space, the compressions `T Π K` of a bounded `T` that sends
`D` to regular vectors are finite-rank operators with regular range vectors, which is how bounded
operators are approximated by smoothing operators from a space compactly embedded in `L²`.

## The argument

The image of the closed unit ball under `K` is totally bounded, so it is covered by finitely many
balls of radius `ε / 2`; moving their centres by less than `ε / 2` puts them in `D`. For `‖x‖ ≤ 1`
the vector `K x` is then within `ε` of one of these points, which lie in the span `V`, and
`‖K x - Π K x‖` is the distance from `K x` to `V` (`Submodule.dist_starProjection_eq_infDist`).
-/

public section

open Metric

namespace IsCompactOperator

variable {𝕜 X H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Compressions of a compact operator.** Let `K : X → H` be a compact operator into an inner
product space and `D` a dense subset of `H`. For every `ε > 0` there is a finite set `s ⊆ D` such
that the orthogonal projection `Π` onto the span of `s` satisfies `‖K - Π K‖ ≤ ε`. -/
theorem exists_finset_subset_norm_sub_starProjection_span_comp_le {K : X →L[𝕜] H}
    (hK : IsCompactOperator K) {D : Set H} (hD : Dense D) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset H, (s : Set H) ⊆ D ∧
      ‖K - (Submodule.span 𝕜 (s : Set H)).starProjection ∘L K‖ ≤ ε := by
  classical
  -- Finitely many balls of radius `ε / 2` cover the image of the closed unit ball.
  obtain ⟨t, ht, hcover⟩ := totallyBounded_iff.1
    (hK.totallyBounded_image_closedBall (f := (K : X →ₗ[𝕜] H)) 1) (ε / 2) (by positivity)
  -- Move every centre into `D`.
  choose d hdD hd using fun y : H ↦ hD.exists_dist_lt y (half_pos hε)
  refine ⟨ht.toFinset.image d, ?_, ?_⟩
  · rw [Finset.coe_image, Set.Finite.coe_toFinset]
    exact Set.image_subset_iff.2 fun y _ ↦ hdD y
  set V := Submodule.span 𝕜 ((ht.toFinset.image d : Finset H) : Set H)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 <| hcover <|
    Set.mem_image_of_mem K (mem_closedBall_zero_iff.2 hx.le)
  have hdV : d y ∈ V := Submodule.subset_span (by simpa using ⟨y, hy, rfl⟩)
  rw [sub_apply, ContinuousLinearMap.comp_apply, ← dist_eq_norm,
    Submodule.dist_starProjection_eq_infDist]
  calc infDist (K x) V ≤ dist (K x) (d y) := infDist_le_dist_of_mem hdV
    _ ≤ dist (K x) y + dist y (d y) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (mem_ball.1 hxy).le (hd y).le
    _ = ε := add_halves ε

end IsCompactOperator
