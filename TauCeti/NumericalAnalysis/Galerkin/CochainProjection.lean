/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The discrete Poincaré inequality from a cochain projection

Let `d : V₀ → V₁` be a linear map out of an inner product space, the differential of one
segment of a Hilbert complex with the graph norm on its domain, and suppose that it satisfies a
**Poincaré inequality** `‖z‖ ≤ c_P ‖d z‖` on the orthogonal complement of its kernel. A
discretization takes subspaces `V_h⁰ ≤ V₀` and `V_h¹ ≤ V₁` with `d V_h⁰ ⊆ V_h¹`, and a
**cochain projection**: a bounded operator `π₀` with values in `V_h⁰` and a map `π₁` fixing
`V_h¹`, which commute with the differential, `d ∘ π₀ = π₁ ∘ d`. For finite element spaces of
differential forms these are the bounded commuting projections onto the Lagrange, Nédélec and
Raviart–Thomas spaces, and `d` is the gradient, curl or divergence.

This file shows that the cochain projection transfers the Poincaré inequality to the subspaces,
with the constant multiplied by `‖π₀‖`. Such a constant is uniform in the mesh as soon as the
projections are uniformly bounded, which is how the stability of mixed finite element methods
(the discrete inf-sup condition) is derived from the continuous Poincaré inequality.

## Main results

* `TauCeti.exists_mem_apply_eq_and_norm_le_of_cochainProjection`: **discrete lifting**. Every
  `q ∈ V_h¹` in the range of `d` is `d v` for some `v ∈ V_h⁰` with `‖v‖ ≤ c_P ‖π₀‖ ‖q‖`.
* `TauCeti.norm_le_of_cochainProjection`: **the discrete Poincaré inequality**.
  `‖v‖ ≤ c_P ‖π₀‖ ‖d v‖` for every `v ∈ V_h⁰` orthogonal to the discrete kernel
  `ker d ⊓ V_h⁰`.
* `TauCeti.infSup_flip_restrict_of_cochainProjection`: **the discrete inf-sup condition**. Over
  `ℝ`, if `V_h¹ ≤ range d`, the bilinear form `b(v, q) = ⟪d v, q⟫` satisfies
  `(c_P ‖π₀‖)⁻¹ ‖q‖ ≤ ‖b(·, q)|_{V_h⁰}‖` for `q ∈ V_h¹`, the hypothesis on `b` in the error
  bounds `TauCeti.norm_sub_le_of_isDiscreteMixedSolution` for mixed Galerkin methods. Applied
  to the divergence on `H(div)`, with Raviart–Thomas and piecewise polynomial spaces and bounded
  commuting projections onto them, it gives the discrete inf-sup condition of the mixed method
  for a diffusion problem.

None of these statements needs `V_h⁰` or `V_h¹` to be closed or finite-dimensional, nor `π₁`
to be linear or bounded: it enters only through its fixing `V_h¹` and the commuting relation
on the range of `d`.

## References

* D. N. Arnold, *Finite Element Exterior Calculus*, CBMS-NSF Regional Conference Series in
  Applied Mathematics 93, SIAM, 2018: Theorem 5.3 (the discrete Poincaré inequality).
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021: Theorem 23.12 (bounded commuting projections onto finite element spaces).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 51.10 (the discrete inf-sup condition for Raviart–Thomas
  elements, by the same lifting argument).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 V₀ V₁ : Type*} [RCLike 𝕜] [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀]
  [SeminormedAddCommGroup V₁] [Module 𝕜 V₁] {d : V₀ →ₗ[𝕜] V₁}
  [(LinearMap.ker d).HasOrthogonalProjection] {Vh₀ : Submodule 𝕜 V₀} {Vh₁ : Submodule 𝕜 V₁}
  {π₀ : V₀ →L[𝕜] V₀} {π₁ : V₁ → V₁} {cP : ℝ}

/-- **Discrete lifting.** Let `d` satisfy the Poincaré inequality `‖z‖ ≤ c_P ‖d z‖` on
`(ker d)ᗮ`, and let `π₀` take values in `V_h⁰`, `π₁` fix `V_h¹`, and `d ∘ π₀ = π₁ ∘ d`. Then
every `q ∈ V_h¹` in the range of `d` is `d v` for some `v ∈ V_h⁰` with
`‖v‖ ≤ c_P ‖π₀‖ ‖q‖`. -/
theorem exists_mem_apply_eq_and_norm_le_of_cochainProjection
    (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖) (hπ₀ : ∀ v, π₀ v ∈ Vh₀)
    (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w) (hcomm : ∀ v, d (π₀ v) = π₁ (d v)) {q : V₁} (hq : q ∈ Vh₁)
    (hqd : q ∈ LinearMap.range d) :
    ∃ v ∈ Vh₀, d v = q ∧ ‖v‖ ≤ cP * ‖π₀‖ * ‖q‖ := by
  obtain ⟨w, rfl⟩ := hqd
  -- The component `z` of `w` orthogonal to `ker d` has `d z = d w` and `‖z‖ ≤ c_P ‖d w‖`;
  -- its projection `π₀ z` is the lift.
  set z := w - (LinearMap.ker d).starProjection w
  have hdz : d z = d w := by
    rw [map_sub, LinearMap.mem_ker.1 ((LinearMap.ker d).starProjection_apply_mem w), sub_zero]
  refine ⟨π₀ z, hπ₀ z, by rw [hcomm, hdz, hπ₁ _ hq], ?_⟩
  calc ‖π₀ z‖ ≤ ‖π₀‖ * ‖z‖ := π₀.le_opNorm z
    _ ≤ ‖π₀‖ * (cP * ‖d z‖) := by
      gcongr
      exact hP z ((LinearMap.ker d).sub_starProjection_mem_orthogonal w)
    _ = cP * ‖π₀‖ * ‖d w‖ := by rw [hdz]; ring

/-- **The discrete Poincaré inequality.** Let `d` satisfy the Poincaré inequality
`‖z‖ ≤ c_P ‖d z‖` on `(ker d)ᗮ`, let `d V_h⁰ ⊆ V_h¹`, and let `π₀` take values in `V_h⁰`, `π₁`
fix `V_h¹`, and `d ∘ π₀ = π₁ ∘ d`. Then `‖v‖ ≤ c_P ‖π₀‖ ‖d v‖` for every `v ∈ V_h⁰` orthogonal
to the discrete kernel `ker d ⊓ V_h⁰`. -/
theorem norm_le_of_cochainProjection (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖)
    (hd : Vh₀.map d ≤ Vh₁) (hπ₀ : ∀ v, π₀ v ∈ Vh₀) (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w)
    (hcomm : ∀ v, d (π₀ v) = π₁ (d v)) {v : V₀} (hv : v ∈ Vh₀)
    (hvK : v ∈ (LinearMap.ker d ⊓ Vh₀)ᗮ) :
    ‖v‖ ≤ cP * ‖π₀‖ * ‖d v‖ := by
  obtain ⟨w, hw, hdw, hnorm⟩ := exists_mem_apply_eq_and_norm_le_of_cochainProjection hP hπ₀
    hπ₁ hcomm (hd (Submodule.mem_map_of_mem hv)) (LinearMap.mem_range_self d v)
  refine le_trans ?_ hnorm
  -- `w - v` lies in the discrete kernel, so `‖w‖² = ‖v‖² + ‖w - v‖²` by Pythagoras.
  have hwv : w - v ∈ LinearMap.ker d ⊓ Vh₀ :=
    Submodule.mem_inf.2 ⟨by simp [hdw], Vh₀.sub_mem hw hv⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (w - v)
    (Submodule.inner_left_of_mem_orthogonal hwv hvK)
  rw [add_sub_cancel] at hpyth
  nlinarith [norm_nonneg v, norm_nonneg w, mul_self_nonneg ‖w - v‖]

section Real

variable {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] {d : V₀ →ₗ[ℝ] V₁}
  [(LinearMap.ker d).HasOrthogonalProjection] {Vh₀ : Submodule ℝ V₀} {Vh₁ : Submodule ℝ V₁}
  {π₀ : V₀ →L[ℝ] V₀} {π₁ : V₁ → V₁} {cP : ℝ}

/-- **The discrete inf-sup condition from a cochain projection.** Let `B` bundle the bilinear
form `b(v, q) = ⟪d v, q⟫`, let `d` satisfy the Poincaré inequality `‖z‖ ≤ c_P ‖d z‖` on
`(ker d)ᗮ`, and let `π₀` take values in `V_h⁰`, `π₁` fix `V_h¹`, and `d ∘ π₀ = π₁ ∘ d`. If every
member of `V_h¹` lies in the range of `d`, then `b` satisfies the discrete inf-sup condition on
`V_h⁰ × V_h¹` with constant `(c_P ‖π₀‖)⁻¹`. -/
theorem infSup_flip_restrict_of_cochainProjection {B : V₀ →L[ℝ] StrongDual ℝ V₁}
    (hB : ∀ v q, B v q = ⟪d v, q⟫_ℝ) (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖)
    (hπ₀ : ∀ v, π₀ v ∈ Vh₀) (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w) (hcomm : ∀ v, d (π₀ v) = π₁ (d v))
    (hrange : Vh₁ ≤ LinearMap.range d) (q : Vh₁) :
    (cP * ‖π₀‖)⁻¹ * ‖q‖ ≤ ‖(B.flip q).comp Vh₀.subtypeL‖ := by
  obtain ⟨v, hv, hdv, hnorm⟩ := exists_mem_apply_eq_and_norm_le_of_cochainProjection hP hπ₀ hπ₁
    hcomm q.property (hrange q.property)
  set F := (B.flip q).comp Vh₀.subtypeL
  -- Testing with the lift `v` of `q`: `‖q‖² = b(v, q) ≤ ‖F‖ ‖v‖ ≤ ‖F‖ c_P ‖π₀‖ ‖q‖`.
  have hsq : ‖(q : V₁)‖ ^ 2 ≤ ‖F‖ * (cP * ‖π₀‖ * ‖(q : V₁)‖) :=
    calc ‖(q : V₁)‖ ^ 2 = F ⟨v, hv⟩ := by simp [F, hB, hdv]
      _ ≤ ‖F ⟨v, hv⟩‖ := Real.le_norm_self _
      _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (cP * ‖π₀‖ * ‖(q : V₁)‖) := by gcongr
  rw [← Submodule.norm_coe]
  rcases (norm_nonneg (q : V₁)).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    exact norm_nonneg F
  rcases le_or_gt (cP * ‖π₀‖) 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hc) hq.le).trans (norm_nonneg F)
  rw [inv_mul_le_iff₀ hc]
  nlinarith

end Real

end TauCeti
