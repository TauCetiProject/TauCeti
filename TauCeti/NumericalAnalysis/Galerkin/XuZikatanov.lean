/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.ObliqueProjection

/-!
# The Xu–Zikatanov bound for Galerkin approximations

A bounded bilinear form on a trial space `H` and a test space `W` is bundled as
`A : H →L[𝕜] StrongDual 𝕜 W`, so that `A v w` is `a(v, w)`. Given subspaces `X ⊆ H` and
`Y ⊆ W`, an element `u_h ∈ X` is a Galerkin approximation of `u ∈ H` when the error is
orthogonal to the test space: `a(u - u_h, w) = 0` for every `w ∈ Y`.

If `a` satisfies the discrete inf-sup condition `α ‖v‖ ≤ ‖a(v, ·)|_Y‖` on `X` with `α > 0`, the
map `u ↦ u_h`, defined where a Galerkin approximation exists, is a projection onto `X` of norm at
most `‖A‖ / α`, and Babuška's argument bounds the error by `1 + ‖A‖ / α` times the best
approximation error. When the trial space is an inner product space and `X ≠ ⊥`, Kato's
principle `TauCeti.norm_le_mul_norm_add_of_left` gives the complementary projection
`u ↦ u - u_h` the same bound, which removes the summand `1`:
`‖u - u_h‖ ≤ ‖A‖ / α * infDist u X`. For a coercive form with constant `α`, taking `Y = X`, this
is Céa's lemma with constant `‖A‖ / α`.

The inner product is used on the trial space only. The test space `W` is any normed space, and
neither the finite dimension of `X` and `Y`, nor their equal dimension, nor the completeness of
either space is needed: the bound holds whenever a Galerkin approximation exists. The hypothesis
`X ≠ ⊥` cannot be dropped: for `X = ⊥` the inf-sup condition holds for every `α`, and `u_h = 0`.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_infSup_of_hilbert`: the Xu–Zikatanov bound
  `‖u - u_h‖ ≤ ‖A‖ / α * infDist u X`.

## References

* J. Xu and L. Zikatanov, *Some observations on Babuška and Brezzi theories*, Numer. Math. 94
  (2003), 195–202, Theorem 2.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Lemma 26.18.
-/

public section

open Metric

namespace ContinuousLinearMap

variable {𝕜 H W : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The Xu–Zikatanov bound.** Let `A` satisfy the discrete inf-sup condition with constant
`α > 0` on a nonzero subspace `X` of an inner product space `H`, tested against `Y ⊆ W`. If
`u_h ∈ X` and `A (u - u_h)` vanishes on `Y`, then `‖u - u_h‖ ≤ ‖A‖ / α * infDist u X`. This
sharpens Babuška's constant `1 + ‖A‖ / α`. -/
theorem norm_sub_le_of_infSup_of_hilbert (A : H →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 H)
    (Y : Submodule 𝕜 W) (hX : X ≠ ⊥) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) {u : H} {uh : X}
    (horth : ∀ w : Y, A (u - uh) w = 0) :
    ‖u - uh‖ ≤ ‖A‖ / α * infDist u (X : Set H) := by
  -- the vectors `z` with `a(z, w) = 0` for all `w ∈ Y`
  set N : Submodule 𝕜 H := ⨅ w : Y, LinearMap.ker (A.flip w : H →ₗ[𝕜] 𝕜)
  have hmemN : ∀ z, z ∈ N ↔ ∀ w : Y, A z w = 0 := by simp [N]
  -- the inf-sup condition bounds the projection onto `X` along `N`
  have hbound : ∀ m ∈ X, ∀ n ∈ N, ‖m‖ ≤ ‖A‖ / α * ‖m + n‖ := by
    intro m hm n hn
    rw [div_mul_eq_mul_div, le_div_iff₀' hα]
    calc α * ‖m‖ ≤ ‖(A m).comp Y.subtypeL‖ := by simpa using hstab ⟨m, hm⟩
      _ = ‖(A (m + n)).comp Y.subtypeL‖ := by
        congr 1
        ext w
        simp [(hmemN n).mp hn w]
      _ ≤ ‖A (m + n)‖ := (opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le Y))
      _ ≤ ‖A‖ * ‖m + n‖ := le_opNorm _ _
  -- Kato's principle bounds the complementary projection, `u - x ↦ u - u_h`, for each `x ∈ X`
  have key : ∀ x ∈ (X : Set H), ‖u - uh‖ ≤ ‖A‖ / α * dist u x := fun x hx ↦ by
    have := TauCeti.norm_le_mul_norm_add_of_left hX hbound (X.sub_mem uh.property hx)
      ((hmemN _).mpr horth)
    rwa [show (uh : H) - x + (u - uh) = u - x by abel, ← dist_eq_norm u x] at this
  refine ((isGLB_infDist ⟨0, X.zero_mem⟩).mul_left (div_nonneg (norm_nonneg A) hα.le)).2 ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact key x hx

end ContinuousLinearMap
