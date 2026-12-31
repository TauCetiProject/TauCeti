/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Normed.Group.Basic
public import TauCeti.Analysis.Normed.Operator.Restrict

/-!
# The Strang lemmas

A Galerkin method is *perturbed* when the discrete problem uses a form or data that differ from
the exact ones (numerical quadrature, approximate geometry), and *nonconforming* when the discrete
trial space does not lie in the space of the exact solution (Crouzeix–Raviart elements,
discontinuous Galerkin methods). The Strang lemmas bound the error of such methods by an
approximation error plus a consistency error measuring how far the exact solution is from solving
the discrete problem. Bilinear forms are bundled as `A : V →L[𝕜] StrongDual 𝕜 W`, so that
`A v w = a(v, w)`, and stability is an inf-sup condition `α ‖v‖ ≤ ‖A_h v‖` with an explicit
constant `α > 0`.

## Main results

* `ContinuousLinearMap.norm_sub_le_strang_first`: the **first Strang lemma**. If `A u = ℓ`, and
  `u_h ∈ X` solves a perturbed discrete problem `A_h u_h = ℓ_h` posed with a form
  `A_h : X →L[𝕜] Y⋆` that is stable with constant `α`, then for every `v ∈ X`,
  `‖u - u_h‖ ≤ (1 + ‖A‖ / α) ‖u - v‖ + ‖ℓ_h - ℓ|_Y + (A v)|_Y - A_h v‖ / α`.
* `ContinuousLinearMap.norm_sub_le_strang_second`: the **second Strang lemma**. If the trial
  space `X_h` is a subspace of a larger space `Z` containing `u`, and `A_h : Z →L[𝕜] W⋆` is stable
  on `X_h`, then `A_h u_h = ℓ_h` gives
  `‖u - u_h‖ ≤ (1 + ‖A_h‖ / α) * infDist u X_h + ‖ℓ_h - A_h u‖ / α`.
* `Submodule.norm_sub_sq_le_strang_energy` and `Submodule.norm_sub_le_strang_energy`: **Strang's
  lemma in the energy inner product**. In an inner product space, for every `u` and every `u_h`
  in a subspace `X_h`,
  `‖u - u_h‖ ^ 2 ≤ infDist u X_h ^ 2 + ‖⟪u - u_h, ·⟫|_{X_h}‖ ^ 2`, and hence
  `‖u - u_h‖ ≤ infDist u X_h + ‖⟪u - u_h, ·⟫|_{X_h}‖`.

None of these results needs completeness or finite dimension.

## References

* Prior formalization: [lean-NASC](https://github.com/bjbraams/lean-NASC), commit `8efdbf7`,
  `NASC/Galerkin.lean`, `NASC.norm_galerkinError_le_strang` (first Strang lemma). The proofs here
  were written independently from the textbook arguments below.

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 27.12 (the first Strang lemma) and Lemma 27.15 (the second
  Strang lemma).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, (10.1.9) (Strang's lemma in the energy norm).
* G. Strang, *Variational crimes in the finite element method*, in *The Mathematical Foundations
  of the Finite Element Method with Applications to Partial Differential Equations*, Academic
  Press, 1972, pp. 689–710.
-/

public section

open Metric RCLike
open scoped InnerProductSpace

/-- Scalar Strang estimate for a squared discrete error `N`. Stability with constant `α`,
a residual bounded by `R` per unit error, and a scaled continuity bound with approximation
term `E` and coefficient `C` suffice even without a normed space of trial functions.
Here `A`, `B` and `L` are the discrete, comparison and exact actions on the error. -/
theorem TauCeti.discrete_error_sq_le_strang {α C N A B L E R : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hN : 0 ≤ N) (hstab : α * N ≤ A - B) (hres : A - L ≤ R * √N)
    (hcont : ∀ t : ℝ, 2 * t * (L - B) ≤ E + t ^ 2 * C * N) :
    N ≤ (1 + C) / α ^ 2 * (E + R ^ 2) := by
  let t := α / (1 + C)
  have ht : 0 < t := by unfold t; positivity
  have hscale : t * (1 + C) = α := div_mul_cancel₀ _ (by positivity)
  have hR : 2 * t * (A - L) ≤ R ^ 2 + t ^ 2 * N := by
    have hsq := two_mul_le_add_sq R (t * √N)
    rw [mul_pow, Real.sq_sqrt hN] at hsq
    linarith only [hsq, mul_le_mul_of_nonneg_left hres ht.le]
  have h : t * α * N ≤ E + R ^ 2 := by
    linarith only [hR, hcont t, mul_le_mul_of_nonneg_left hstab ht.le,
      congrArg (fun x ↦ t * x * N) hscale]
  calc N = (1 + C) / α ^ 2 * (t * α * N) := by
        unfold t
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

namespace ContinuousLinearMap

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The first Strang lemma.** Let `A u = ℓ`, and let `u_h` in the trial space `X` solve the
perturbed discrete problem `A_h u_h = ℓ_h`, posed with a form `A_h : X →L[𝕜] Y⋆` on a test space
`Y` and stable with constant `α > 0`: `α ‖v‖ ≤ ‖A_h v‖` for `v ∈ X`. Then for every `v ∈ X`
the error is bounded by an approximation error and a consistency error,
`‖u - u_h‖ ≤ (1 + ‖A‖ / α) ‖u - v‖ + ‖ℓ_h - ℓ|_Y + (A v)|_Y - A_h v‖ / α`. -/
theorem norm_sub_le_strang_first (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) (Ah : X →L[𝕜] StrongDual 𝕜 Y) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖Ah v‖) {u : V} {uh : X} {ℓ : StrongDual 𝕜 W}
    {ℓh : StrongDual 𝕜 Y} (hu : A u = ℓ) (huh : Ah uh = ℓh) (v : X) :
    ‖u - uh‖ ≤ (1 + ‖A‖ / α) * ‖u - v‖ +
      ‖ℓh - ℓ.comp Y.subtypeL + (A v).comp Y.subtypeL - Ah v‖ / α := by
  set c := ℓh - ℓ.comp Y.subtypeL + (A v).comp Y.subtypeL - Ah v with hc
  -- `A_h (u_h - v)` is the consistency error plus the restriction of `A (u - v)` to `Y`.
  have hsplit : Ah (uh - v) = c + (A (u - (v : V))).comp Y.subtypeL := by
    rw [map_sub, huh, map_sub, hu, sub_comp, hc]
    abel
  have hres : ‖(A (u - (v : V))).comp Y.subtypeL‖ ≤ ‖A‖ * ‖u - v‖ := by
    rw [map_sub, sub_comp]
    exact (norm_comp_subtypeL_sub_comp_subtypeL_le (A u) (A v) Y).trans
      (by simpa only [map_sub] using A.le_opNorm (u - (v : V)))
  refine TauCeti.norm_sub_le_of_mul_norm_sub_le hα ?_
  calc α * ‖(uh : V) - v‖ = α * ‖uh - v‖ := by rw [← Submodule.coe_sub, Submodule.norm_coe]
    _ ≤ ‖Ah (uh - v)‖ := hstab _
    _ ≤ ‖c‖ + ‖A‖ * ‖u - v‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right hres _)

/-- **The second Strang lemma.** Let the trial space `X_h` be a subspace of a normed space `Z`
containing the exact solution `u`, and let `A_h : Z →L[𝕜] W⋆` be stable on `X_h` with constant
`α > 0`: `α ‖v‖ ≤ ‖A_h v‖` for `v ∈ X_h`. If `u_h ∈ X_h` solves `A_h u_h = ℓ_h`, then
`‖u - u_h‖ ≤ (1 + ‖A_h‖ / α) * infDist u X_h + ‖ℓ_h - A_h u‖ / α`. The last term is the
consistency error: it vanishes when `u` solves the discrete equations. -/
theorem norm_sub_le_strang_second {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (Ah : Z →L[𝕜] StrongDual 𝕜 W) (Xh : Submodule 𝕜 Z) {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : Xh, α * ‖v‖ ≤ ‖Ah v‖) (u : Z) {uh : Xh} {ℓh : StrongDual 𝕜 W}
    (huh : Ah uh = ℓh) :
    ‖u - uh‖ ≤ (1 + ‖Ah‖ / α) * infDist u (Xh : Set Z) + ‖ℓh - Ah u‖ / α := by
  set C := 1 + ‖Ah‖ / α
  have hC : 0 < C := by positivity
  -- The bound with a single comparison function `v ∈ X_h` in place of the best approximation.
  have hv (v : Z) (hv : v ∈ Xh) : ‖u - uh‖ ≤ C * dist u v + ‖ℓh - Ah u‖ / α := by
    rw [dist_eq_norm]
    refine TauCeti.norm_sub_le_of_mul_norm_sub_le hα ?_
    calc α * ‖(uh : Z) - v‖ ≤ ‖Ah ((uh : Z) - v)‖ := by
          have h := hstab (uh - ⟨v, hv⟩)
          rwa [← Submodule.norm_coe, Submodule.coe_sub] at h
      _ = ‖(ℓh - Ah u) + Ah (u - v)‖ := by
        congr 1
        rw [map_sub, map_sub, huh]
        abel
      _ ≤ ‖ℓh - Ah u‖ + ‖Ah‖ * ‖u - v‖ :=
        (norm_add_le _ _).trans (by gcongr; exact le_opNorm _ _)
  -- Pass to the infimum over `v ∈ X_h`.
  have hinf : ‖u - uh‖ - ‖ℓh - Ah u‖ / α ≤ C * infDist u (Xh : Set Z) := by
    apply ((isGLB_infDist ⟨0, Xh.zero_mem⟩).mul_left hC.le).2
    rintro _ ⟨_, ⟨v, hv', rfl⟩, rfl⟩
    exact sub_le_iff_le_add.2 (hv v hv')
  exact sub_le_iff_le_add.1 hinf

end ContinuousLinearMap

namespace Submodule

variable {𝕜 Z : Type*} [RCLike 𝕜] [SeminormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]

/-- **Strang's lemma in the energy inner product**, squared form. In an inner product space, for
every `u` and every `u_h` in a subspace `X_h`, the error is bounded by the best approximation
error and the norm of the restriction of `⟪u - u_h, ·⟫` to `X_h`:
`‖u - u_h‖ ^ 2 ≤ infDist u X_h ^ 2 + ‖⟪u - u_h, ·⟫|_{X_h}‖ ^ 2`. -/
theorem norm_sub_sq_le_strang_energy (Xh : Submodule 𝕜 Z) (u : Z) (uh : Xh) :
    ‖u - uh‖ ^ 2 ≤
      infDist u (Xh : Set Z) ^ 2 + ‖(innerSL 𝕜 (u - uh)).comp Xh.subtypeL‖ ^ 2 := by
  set e := u - uh
  set N := ‖(innerSL 𝕜 e).comp Xh.subtypeL‖
  -- For `v ∈ X_h` and `w = v - u_h ∈ X_h`, expanding `‖u - v‖ ^ 2 = ‖e - w‖ ^ 2` gives
  -- `‖e‖ ^ 2 ≤ ‖u - v‖ ^ 2 + 2 N ‖w‖ - ‖w‖ ^ 2 ≤ ‖u - v‖ ^ 2 + N ^ 2`.
  have hv (v : Z) (hv : v ∈ Xh) : ‖e‖ ^ 2 - N ^ 2 ≤ dist u v ^ 2 := by
    set w : Xh := ⟨v, hv⟩ - uh
    have hew : e - w = u - v := by simp [e, w]
    have hre : re ⟪e, (w : Z)⟫_𝕜 ≤ N * ‖w‖ :=
      calc re ⟪e, (w : Z)⟫_𝕜 ≤ ‖⟪e, (w : Z)⟫_𝕜‖ := re_le_norm _
        _ = ‖(innerSL 𝕜 e).comp Xh.subtypeL w‖ := by
          rw [ContinuousLinearMap.comp_apply, subtypeL_apply, innerSL_apply_apply]
        _ ≤ N * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    have hsq := norm_sub_sq (𝕜 := 𝕜) e (w : Z)
    rw [hew, norm_coe] at hsq
    rw [dist_eq_norm, hsq]
    nlinarith [sq_nonneg (N - ‖w‖)]
  have hinf : √(‖e‖ ^ 2 - N ^ 2) ≤ infDist u (Xh : Set Z) :=
    (le_infDist ⟨0, Xh.zero_mem⟩).2 fun v hv' ↦
      (Real.sqrt_le_left dist_nonneg).2 (hv v hv')
  have := (Real.sqrt_le_left infDist_nonneg).1 hinf
  linarith

/-- **Strang's lemma in the energy inner product.** In an inner product space, for every `u` and
every `u_h` in a subspace `X_h`,
`‖u - u_h‖ ≤ infDist u X_h + ‖⟪u - u_h, ·⟫|_{X_h}‖`. When the norm is the energy norm of a
discrete symmetric coercive form `a_h`, and `u_h` solves the discrete equations with load
`ℓ_h`, the restricted functional is the consistency residual `v ↦ a_h(u, v) - ℓ_h(v)`.
See `Submodule.norm_sub_sq_le_strang_energy` for the sharper squared form. -/
theorem norm_sub_le_strang_energy (Xh : Submodule 𝕜 Z) (u : Z) (uh : Xh) :
    ‖u - uh‖ ≤ infDist u (Xh : Set Z) + ‖(innerSL 𝕜 (u - uh)).comp Xh.subtypeL‖ := by
  have h := Xh.norm_sub_sq_le_strang_energy u uh
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _)
    (add_nonneg infDist_nonneg (norm_nonneg _)) two_ne_zero]
  nlinarith [infDist_nonneg (x := u) (s := (Xh : Set Z)),
    norm_nonneg ((innerSL 𝕜 (u - uh)).comp Xh.subtypeL)]

end Submodule
