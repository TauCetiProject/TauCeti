/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The abstract Aubin–Nitsche lemma

A Galerkin error `e` is usually estimated in the norm of the space `V` on which the problem is
posed, such as `H¹`. The duality argument of Aubin and Nitsche estimates it in a weaker norm,
such as `L²`, given by a bounded map `J : V → H` into an inner product space. If every dual
problem `a(v, z) = ⟪g, J v⟫` with data `g ∈ H` has a solution `z` that the trial space `X`
approximates to within `δ ‖g‖`, then Galerkin orthogonality of `e` to `X` gives
`‖J e‖ ≤ ‖A‖ δ ‖e‖`. For finite elements `δ` is a positive power of the mesh size, so the error
in the weak norm converges faster than the error in the norm of `V`.

The bilinear form is bundled as `A : V →L[𝕜] StrongDual 𝕜 V`, so that `A v w = a(v, w)`. Over
`ℂ` the dual problem pairs `g` on the left of the inner product, so that `v ↦ ⟪g, J v⟫` is
linear like `v ↦ a(v, z)`; over `ℝ` the order does not matter.

## Main results

* `ContinuousLinearMap.norm_le_of_dualApproximation`: the **abstract Aubin–Nitsche lemma**.

## References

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

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **The abstract Aubin–Nitsche lemma.** Let `A : V →L[𝕜] V⋆` be a bounded bilinear form,
`J : V →L[𝕜] H` a bounded map into an inner product space, and `e ∈ V` orthogonal to a trial
space `X` in the sense that `A e v = 0` for `v ∈ X`. Suppose that for every `g ∈ H` the dual
problem `A v z = ⟪g, J v⟫` for all `v` has a solution `z` within distance `δ ‖g‖` of `X`. Then
`‖J e‖ ≤ ‖A‖ δ ‖e‖`. -/
theorem norm_le_of_dualApproximation (A : V →L[𝕜] StrongDual 𝕜 V) (J : V →L[𝕜] H)
    (X : Submodule 𝕜 V) {e : V} (horth : ∀ v : X, A e v = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdual : ∀ g : H, ∃ z : V, (∀ v, A v z = ⟪g, J v⟫_𝕜) ∧ ∃ w : X, ‖z - w‖ ≤ δ * ‖g‖) :
    ‖J e‖ ≤ ‖A‖ * δ * ‖e‖ := by
  -- Test the dual problem with data `g = J e` against `v = e`, and subtract `w ∈ X`.
  obtain ⟨z, hz, w, hw⟩ := hdual (J e)
  have hsq : ‖J e‖ ^ 2 ≤ ‖A‖ * δ * ‖e‖ * ‖J e‖ :=
    calc ‖J e‖ ^ 2 = ‖A e (z - w)‖ := by
          rw [map_sub, horth, sub_zero, hz, inner_self_eq_norm_sq_to_K, norm_pow,
            RCLike.norm_ofReal, abs_norm]
      _ ≤ ‖A e‖ * ‖z - w‖ := le_opNorm _ _
      _ ≤ ‖A‖ * ‖e‖ * (δ * ‖J e‖) := by gcongr; exact le_opNorm _ _
      _ = ‖A‖ * δ * ‖e‖ * ‖J e‖ := by ring
  rcases (norm_nonneg (J e)).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

end ContinuousLinearMap
