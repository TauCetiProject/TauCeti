/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The abstract Aubin–Nitsche lemma

A Galerkin error `e` is usually estimated in the norm of the space `V` on which the problem is
posed, such as `H¹`. The duality argument of Aubin and Nitsche estimates it in a weaker norm,
such as `L²`, given by a bounded map `J : V → H` into an inner product space. If every dual
problem `a(v, z) = ⟪g, J v⟫` with data `g ∈ H` has a solution `z` that the trial space `X`
approximates with infimum error at most `δ ‖g‖`, then Galerkin orthogonality of `e` to `X` gives
`‖J e‖ ≤ ‖A‖ δ ‖e‖`. When dual regularity and approximation estimates give `δ ≤ C hˢ`
for `s > 0` uniformly over the meshes, the weak-norm bound gains a factor `hˢ`.

The bilinear form is bundled as `A : V →L[𝕜] StrongDual 𝕜 V`, so that `A v w = a(v, w)`. Over
`ℂ` the dual problem pairs `g` on the left of the inner product, so that `v ↦ ⟪g, J v⟫` is
linear like `v ↦ a(v, z)`; over `ℝ` the order does not matter.

## Main results

* `ContinuousLinearMap.norm_le_of_dualApproximation`: the **abstract Aubin–Nitsche lemma**.
* `ContinuousLinearMap.norm_map_sub_starProjection_le`,
  `ContinuousLinearMap.norm_map_sub_starProjection_le_sq_mul`: constructive bounds for
  orthogonal projection with a nonnegative approximation constant.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, Lemma 1.1, p. 7.

* Prior formalization: [lean-NASC](https://github.com/bjbraams/lean-NASC), commit `8efdbf7`,
  `NASC/Galerkin.lean`, `NASC.norm_weak_galerkinError_le_of_dualApproximation`. The proof here
  was written independently from the textbook arguments below.

* W. Han and K. Atkinson, *Theoretical Numerical Analysis: A Functional Analysis Framework*,
  3rd ed., Springer, 2009, Theorem 10.4.3.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 32.10.
* J.-P. Aubin, *Behavior of the error of the approximate solutions of boundary value problems
  for linear elliptic operators by Galerkin's and finite difference methods*, Ann. Scuola Norm.
  Sup. Pisa (3) 21 (1967), 599–637.
* J. Nitsche, *Ein Kriterium für die Quasi-Optimalität des Ritzschen Verfahrens*, Numer. Math. 11
  (1968), 346–348.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **The abstract Aubin–Nitsche lemma.** Let `A : V →L[𝕜] V⋆` be a bounded bilinear form,
`J : V →L[𝕜] H` a bounded map into an inner product space, and `e ∈ V` orthogonal to a trial
space `X` in the sense that `A e v = 0` for `v ∈ X`. Suppose that for every `g ∈ H` the dual
problem `A v z = ⟪g, J v⟫` for all `v` has a solution `z` with `Metric.infDist z X ≤ δ ‖g‖`.
The infimum need not be attained. Then
`‖J e‖ ≤ ‖A‖ δ ‖e‖`. -/
theorem norm_le_of_dualApproximation (A : V →L[𝕜] StrongDual 𝕜 V) (J : V →L[𝕜] H)
    (X : Submodule 𝕜 V) {e : V} (horth : ∀ v : X, A e v = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdual : ∀ g : H, ∃ z : V, (∀ v, A v z = ⟪g, J v⟫_𝕜) ∧ Metric.infDist z (X : Set V) ≤ δ * ‖g‖) :
    ‖J e‖ ≤ ‖A‖ * δ * ‖e‖ := by
  -- Test the dual problem with data `g = J e` against `v = e`, and subtract any `w ∈ X`.
  obtain ⟨z, hz, hzdist⟩ := hdual (J e)
  have hw (w : X) : ‖J e‖ ^ 2 ≤ ‖A‖ * ‖e‖ * dist z (w : V) := by
    have heq : A e (z - w) = ⟪J e, J e⟫_𝕜 := by
      rw [map_sub, horth, sub_zero, hz]
    calc ‖J e‖ ^ 2 = ‖A e (z - w)‖ := by
          rw [heq]
          simp [inner_self_eq_norm_sq_to_K]
      _ ≤ ‖A‖ * ‖e‖ * dist z (w : V) := by
        rw [dist_eq_norm]
        exact A.le_opNorm₂ _ _
  have hinf : ‖J e‖ ^ 2 ≤ ‖A‖ * ‖e‖ * Metric.infDist z (X : Set V) := by
    apply ((Metric.isGLB_infDist ⟨0, X.zero_mem⟩).mul_left (by positivity)).2
    rintro _ ⟨_, ⟨w, hw', rfl⟩, rfl⟩
    exact hw ⟨w, hw'⟩
  have hsq : ‖J e‖ ^ 2 ≤ ‖A‖ * δ * ‖e‖ * ‖J e‖ := by
    calc ‖J e‖ ^ 2 ≤ ‖A‖ * ‖e‖ * (δ * ‖J e‖) := by
          exact hinf.trans (mul_le_mul_of_nonneg_left hzdist (by positivity))
      _ = ‖A‖ * δ * ‖e‖ * ‖J e‖ := by ring
  rcases (norm_nonneg (J e)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

section AubinNitsche

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

/-- **Constructive Aubin–Nitsche bound.** Let `J : X → Y` be continuous linear between real inner
product spaces, `A : D → Y` linear and onto with `⟪u, v⟫ = ⟪A u, J v⟫` for `u ∈ D`, `v ∈ X`, and
let `P` be the orthogonal projection onto a subspace `V` with `‖v - P v‖ ≤ C ‖A v‖` on `D` and
`C ≥ 0`. Then `‖J (v - P v)‖ ≤ C ‖v - P v‖` for every `v ∈ X`. -/
theorem norm_map_sub_starProjection_le (J : X →L[ℝ] Y) (D : Submodule ℝ X) (A : D →ₗ[ℝ] Y)
    (hA : Function.Surjective A) (hAJ : ∀ (u : D) (v : X), inner ℝ (u : X) v = inner ℝ (A u) (J v))
    (V : Submodule ℝ X) [V.HasOrthogonalProjection] {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : D, ‖(v : X) - V.starProjection v‖ ≤ C * ‖A v‖) (v : X) :
    ‖J (v - V.starProjection v)‖ ≤ C * ‖v - V.starProjection v‖ := by
  have h := ContinuousLinearMap.norm_le_of_dualApproximation (innerSL ℝ) J V
    (e := v - V.starProjection v) (fun w ↦ ?_) hC fun g ↦ ?_
  · refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hC (norm_nonneg _)) (norm_innerSL_le ℝ)
  · rw [innerSL_apply_apply]
    exact V.starProjection_inner_eq_zero v w w.property
  · obtain ⟨z, rfl⟩ := hA g
    refine ⟨z, fun w ↦ ?_, ?_⟩
    · rw [innerSL_apply_apply, real_inner_comm, hAJ]
    · refine (Metric.infDist_le_dist_of_mem (V.starProjection_apply_mem (z : X))).trans ?_
      rw [dist_eq_norm]
      exact hP z

/-- **Constructive Aubin–Nitsche bound, squared constant.** In the setting of
`ContinuousLinearMap.norm_map_sub_starProjection_le`,
`‖J (v - P v)‖ ≤ C² ‖A v‖` for every `v ∈ D`. -/
theorem norm_map_sub_starProjection_le_sq_mul (J : X →L[ℝ] Y) (D : Submodule ℝ X)
    (A : D →ₗ[ℝ] Y) (hA : Function.Surjective A)
    (hAJ : ∀ (u : D) (v : X), inner ℝ (u : X) v = inner ℝ (A u) (J v))
    (V : Submodule ℝ X) [V.HasOrthogonalProjection] {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : D, ‖(v : X) - V.starProjection v‖ ≤ C * ‖A v‖) (v : D) :
    ‖J ((v : X) - V.starProjection v)‖ ≤ C ^ 2 * ‖A v‖ :=
  calc ‖J ((v : X) - V.starProjection v)‖
    _ ≤ C * ‖(v : X) - V.starProjection v‖ := norm_map_sub_starProjection_le J D A hA hAJ V hC hP v
    _ ≤ C * (C * ‖A v‖) := by gcongr; exact hP v
    _ = C ^ 2 * ‖A v‖ := by ring

end AubinNitsche

end ContinuousLinearMap
