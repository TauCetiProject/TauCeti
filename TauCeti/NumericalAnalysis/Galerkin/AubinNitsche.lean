/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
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

## References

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

end ContinuousLinearMap
