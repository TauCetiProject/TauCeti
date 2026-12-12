/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Left and right singular subspaces

A linear map `A : E →ₗ[𝕜] F` between finite-dimensional real or complex inner product
spaces has two positive Gram operators: `A† ∘ₗ A` on `E` and `A ∘ₗ A†` on `F`.
Their point-spectral subspaces, selected by a set of **squared** singular values
`Ω ⊆ ℝ`, are the right and left singular subspaces of `A`.

The definitions reuse `Module.End.pointSpectralSubspace`, rather than creating a
second spectral-subspace construction or naming duplicate Gram operators.
Consequently the general point-spectrum API supplies monotonicity, operator
invariance, and restricted-spectrum containment.

## References

* Y. Yu, T. Wang, R. J. Samworth, *A useful variant of the Davis--Kahan
  theorem for statisticians*, Biometrika **102** (2015), 315--323.
* Adapted from the AIQ-Kitware DKPS formalization (Kitware, Inc.; Apache-2.0):
  https://github.com/AIQ-Kitware/aiq-dkps-formalization
  at `YuWangSamworth2015/YuWangSamworth2015/Core/SingularSubspace.lean`.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The right singular subspace of `A`, selected by the squared singular
values in `Ω`, is the point-spectral subspace of `A† A` on its source. -/
noncomputable def rightSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Submodule 𝕜 E :=
  Module.End.pointSpectralSubspace (A.adjoint ∘ₗ A) Ω

/-- The left singular subspace of `A`, selected by the squared singular
values in `Ω`, is the point-spectral subspace of `A A†` on its target. -/
noncomputable def leftSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Submodule 𝕜 F :=
  Module.End.pointSpectralSubspace (A ∘ₗ A.adjoint) Ω

/-- The defining point-spectral-subspace formula for the right singular block. -/
theorem rightSingularSubspace_eq_pointSpectralSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    A.rightSingularSubspace Ω =
      Module.End.pointSpectralSubspace (A.adjoint ∘ₗ A) Ω :=
  (rfl)

/-- The defining point-spectral-subspace formula for the left singular block. -/
theorem leftSingularSubspace_eq_pointSpectralSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    A.leftSingularSubspace Ω =
      Module.End.pointSpectralSubspace (A ∘ₗ A.adjoint) Ω :=
  (rfl)

/-- The right singular subspace of the adjoint is the left singular subspace
of the original map. -/
@[simp]
theorem rightSingularSubspace_adjoint (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    A.adjoint.rightSingularSubspace Ω = A.leftSingularSubspace Ω := by
  rw [rightSingularSubspace_eq_pointSpectralSubspace, adjoint_adjoint,
    leftSingularSubspace_eq_pointSpectralSubspace]

/-- The left singular subspace of the adjoint is the right singular subspace
of the original map. -/
@[simp]
theorem leftSingularSubspace_adjoint (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    A.adjoint.leftSingularSubspace Ω = A.rightSingularSubspace Ω := by
  rw [leftSingularSubspace_eq_pointSpectralSubspace, adjoint_adjoint,
    rightSingularSubspace_eq_pointSpectralSubspace]

/-- Enlarging the selected squared singular values enlarges the right block. -/
theorem rightSingularSubspace_mono (A : E →ₗ[𝕜] F) {Ω Ω' : Set ℝ}
    (hΩ : Ω ⊆ Ω') : A.rightSingularSubspace Ω ≤ A.rightSingularSubspace Ω' := by
  simpa only [rightSingularSubspace_eq_pointSpectralSubspace] using
    (Module.End.pointSpectralSubspace_mono (A := A.adjoint ∘ₗ A) hΩ)

/-- Enlarging the selected squared singular values enlarges the left block. -/
theorem leftSingularSubspace_mono (A : E →ₗ[𝕜] F) {Ω Ω' : Set ℝ}
    (hΩ : Ω ⊆ Ω') : A.leftSingularSubspace Ω ≤ A.leftSingularSubspace Ω' := by
  simpa only [leftSingularSubspace_eq_pointSpectralSubspace] using
    (Module.End.pointSpectralSubspace_mono (A := A ∘ₗ A.adjoint) hΩ)

/-- The right singular block is invariant under the right Gram operator. -/
theorem map_rightSingularSubspace_le (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Submodule.map (A.adjoint ∘ₗ A) (A.rightSingularSubspace Ω) ≤
      A.rightSingularSubspace Ω := by
  simpa only [rightSingularSubspace_eq_pointSpectralSubspace] using
    (Module.End.map_pointSpectralSubspace_le (A := A.adjoint ∘ₗ A) (Ω := Ω))

/-- The left singular block is invariant under the left Gram operator. -/
theorem map_leftSingularSubspace_le (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Submodule.map (A ∘ₗ A.adjoint) (A.leftSingularSubspace Ω) ≤
      A.leftSingularSubspace Ω := by
  simpa only [leftSingularSubspace_eq_pointSpectralSubspace] using
    (Module.End.map_pointSpectralSubspace_le (A := A ∘ₗ A.adjoint) (Ω := Ω))

/-- All real eigenvalues carried by the right singular block lie in `Ω`. -/
theorem pointSpectrumIn_rightSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Module.End.PointSpectrumIn (A.adjoint ∘ₗ A) (A.rightSingularSubspace Ω) Ω := by
  simpa only [rightSingularSubspace_eq_pointSpectralSubspace] using
    Module.End.pointSpectrumIn_pointSpectralSubspace (A.adjoint ∘ₗ A) Ω

/-- All real eigenvalues carried by the left singular block lie in `Ω`. -/
theorem pointSpectrumIn_leftSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    Module.End.PointSpectrumIn (A ∘ₗ A.adjoint) (A.leftSingularSubspace Ω) Ω := by
  simpa only [leftSingularSubspace_eq_pointSpectralSubspace] using
    Module.End.pointSpectrumIn_pointSpectralSubspace (A ∘ₗ A.adjoint) Ω

/-- The orthogonal complement of the right singular subspace selected by `Ω` is the right
singular subspace selected by the complement of `Ω`. -/
@[simp]
theorem orthogonal_rightSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    (A.rightSingularSubspace Ω)ᗮ = A.rightSingularSubspace Ωᶜ :=
  A.isSymmetric_adjoint_comp_self.orthogonal_pointSpectralSubspace Ω

/-- The orthogonal complement of the left singular subspace selected by `Ω` is the left singular
subspace selected by the complement of `Ω`. -/
@[simp]
theorem orthogonal_leftSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    (A.leftSingularSubspace Ω)ᗮ = A.leftSingularSubspace Ωᶜ := by
  simpa only [rightSingularSubspace_adjoint] using A.adjoint.orthogonal_rightSingularSubspace Ω

/-- `A` maps the right singular subspace selected by `Ω` into the left singular subspace selected
by `Ω`. -/
theorem map_rightSingularSubspace_le_leftSingularSubspace (A : E →ₗ[𝕜] F) (Ω : Set ℝ) :
    (A.rightSingularSubspace Ω).map A ≤ A.leftSingularSubspace Ω :=
  Module.End.map_pointSpectralSubspace_le_of_comp_eq A (comp_assoc _ _ _) Ω

/-- The adjoint `A†` maps the left singular subspace selected by `Ω` into the right singular
subspace selected by `Ω`. -/
theorem map_adjoint_leftSingularSubspace_le_rightSingularSubspace (A : E →ₗ[𝕜] F)
    (Ω : Set ℝ) :
    (A.leftSingularSubspace Ω).map A.adjoint ≤ A.rightSingularSubspace Ω := by
  simpa only [rightSingularSubspace_adjoint, leftSingularSubspace_adjoint] using
    A.adjoint.map_rightSingularSubspace_le_leftSingularSubspace Ω

/-- The orthogonal projections onto the right and the left singular subspaces selected by the
same set `Ω` intertwine `A`: `P_U A = A P_V`. -/
theorem starProjection_leftSingularSubspace_apply (A : E →ₗ[𝕜] F) (Ω : Set ℝ) (x : E) :
    (A.leftSingularSubspace Ω).starProjection (A x) =
      A ((A.rightSingularSubspace Ω).starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (A.map_rightSingularSubspace_le_leftSingularSubspace Ω
      (Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem _ x))) ?_
  rw [← map_sub, orthogonal_leftSingularSubspace]
  refine A.map_rightSingularSubspace_le_leftSingularSubspace Ωᶜ (Submodule.mem_map_of_mem ?_)
  rw [← orthogonal_rightSingularSubspace]
  exact Submodule.sub_starProjection_mem_orthogonal x

/-- The orthogonal projections onto the right and the left singular subspaces selected by the
same set `Ω` intertwine the adjoint: `P_V A† = A† P_U`. -/
theorem starProjection_rightSingularSubspace_adjoint_apply (A : E →ₗ[𝕜] F) (Ω : Set ℝ) (y : F) :
    (A.rightSingularSubspace Ω).starProjection (A.adjoint y) =
      A.adjoint ((A.leftSingularSubspace Ω).starProjection y) := by
  simpa only [leftSingularSubspace_adjoint, rightSingularSubspace_adjoint] using
    A.adjoint.starProjection_leftSingularSubspace_apply Ω y

/-- If the selected squared singular values are at least `c²`, then `A` expands the right singular
subspace by at least `c`: `c ‖x‖ ≤ ‖A x‖`. -/
theorem mul_norm_le_norm_apply_of_mem_rightSingularSubspace (A : E →ₗ[𝕜] F)
    {Ω : Set ℝ} {c : ℝ} (hΩ : Ω ⊆ Set.Ici (c ^ 2)) {x : E} (hx : x ∈ A.rightSingularSubspace Ω) :
    c * ‖x‖ ≤ ‖A x‖ := by
  have h := A.isSymmetric_adjoint_comp_self.le_re_inner_apply_self_of_pointSpectrumIn
    (fun y hy ↦ A.map_rightSingularSubspace_le Ω ⟨y, hy, rfl⟩)
    ((A.pointSpectrumIn_rightSingularSubspace Ω).mono le_rfl hΩ) hx
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← mul_pow] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- If `c ≥ 0` and the selected squared singular values are at most `c²`, then `A` has norm at
most `c` on the right singular subspace: `‖A x‖ ≤ c ‖x‖`. -/
theorem norm_apply_le_mul_norm_of_mem_rightSingularSubspace (A : E →ₗ[𝕜] F)
    {Ω : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hΩ : Ω ⊆ Set.Iic (c ^ 2)) {x : E}
    (hx : x ∈ A.rightSingularSubspace Ω) :
    ‖A x‖ ≤ c * ‖x‖ := by
  have h := A.isSymmetric_adjoint_comp_self.re_inner_apply_self_le_of_pointSpectrumIn
    (fun y hy ↦ A.map_rightSingularSubspace_le Ω ⟨y, hy, rfl⟩)
    ((A.pointSpectrumIn_rightSingularSubspace Ω).mono le_rfl hΩ) hx
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- If the selected squared singular values are at least `c²`, then the adjoint `A†` expands the
left singular subspace by at least `c`: `c ‖y‖ ≤ ‖A† y‖`. -/
theorem mul_norm_le_norm_adjoint_apply_of_mem_leftSingularSubspace (A : E →ₗ[𝕜] F)
    {Ω : Set ℝ} {c : ℝ} (hΩ : Ω ⊆ Set.Ici (c ^ 2)) {y : F} (hy : y ∈ A.leftSingularSubspace Ω) :
    c * ‖y‖ ≤ ‖A.adjoint y‖ :=
  A.adjoint.mul_norm_le_norm_apply_of_mem_rightSingularSubspace hΩ
    (by rwa [rightSingularSubspace_adjoint])

/-- If `c ≥ 0` and the selected squared singular values are at most `c²`, then the adjoint `A†`
has norm at most `c` on the left singular subspace: `‖A† y‖ ≤ c ‖y‖`. -/
theorem norm_adjoint_apply_le_mul_norm_of_mem_leftSingularSubspace (A : E →ₗ[𝕜] F)
    {Ω : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hΩ : Ω ⊆ Set.Iic (c ^ 2)) {y : F}
    (hy : y ∈ A.leftSingularSubspace Ω) :
    ‖A.adjoint y‖ ≤ c * ‖y‖ :=
  A.adjoint.norm_apply_le_mul_norm_of_mem_rightSingularSubspace hc hΩ
    (by rwa [rightSingularSubspace_adjoint])

end LinearMap
