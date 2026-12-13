/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

public import TauCeti.Geometry.Manifold.Cone
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle

/-!
# Normal spaces of regular cone parametrizations

A vector is normal to a cone parametrization precisely when it is orthogonal
to the link position and to the image of the link derivative. In particular,
the cone normal projection kills the radial position and the link derivatives.
-/

public noncomputable section

open Bundle ContinuousLinearMap TauCeti
open scoped Bundle InnerProductSpace Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : M → F} {p : radiusDomain × M}

/-- For a differentiable link, the normal space of the cone is characterized by
orthogonality to the position vector and to all link differential vectors. -/
theorem mem_orthogonalNormalSpace_parametrization_iff
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    {u : TangentSpace 𝓘(ℝ, F) (parametrization f p)} :
    u ∈ orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p ↔
      ⟪f p.2, NormedSpace.fromTangentSpace (parametrization f p) u⟫_ℝ = 0 ∧
        ∀ w : TangentSpace I p.2,
          ⟪mvfderiv I f p.2 w, NormedSpace.fromTangentSpace (parametrization f p) u⟫_ℝ = 0 := by
  rw [mem_orthogonalNormalSpace_iff]
  have h_inner (v : TangentSpace (𝓘(ℝ).prod I) p) :
      ⟪mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p v, u⟫_ℝ =
        ⟪mvfderiv (𝓘(ℝ).prod I) (parametrization f) p v,
          NormedSpace.fromTangentSpace (parametrization f p) u⟫_ℝ := by
    -- For the Euclidean target the tangent space uses the ambient inner product.
    rfl
  constructor
  · intro h
    refine ⟨?_, fun w ↦ ?_⟩
    · have hr := h ((tangentSpaceProdEquiv p).symm (radialVector p.1, 0))
      rwa [h_inner, mvfderiv_parametrization_radial hf] at hr
    · have h_link := h ((tangentSpaceProdEquiv p).symm (0, w))
      rw [h_inner, mvfderiv_parametrization_link hf, real_inner_smul_left] at h_link
      exact (mul_eq_zero.mp h_link).resolve_left (coe_radiusDomain_pos p.1).ne'
  · rintro ⟨h_radial, h_link⟩ v
    simp only [h_inner, mvfderiv_parametrization_apply hf, inner_add_left, real_inner_smul_left,
      h_radial, h_link, mul_zero, add_zero]

variable [FiniteDimensional ℝ F]

/-- The cone normal projection kills the position vector of the link. -/
@[simp]
theorem starProjection_orthogonalNormalSpace_parametrization_position
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2) :
    (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
      ((NormedSpace.fromTangentSpace (parametrization f p)).symm (f p.2)) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  intro u hu
  exact ((mem_orthogonalNormalSpace_parametrization_iff hf).mp hu).1

/-- The cone normal projection kills every link differential vector. -/
@[simp]
theorem starProjection_orthogonalNormalSpace_parametrization_link
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2) (w : TangentSpace I p.2) :
    (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
      ((NormedSpace.fromTangentSpace (parametrization f p)).symm
        (mfderiv I 𝓘(ℝ, F) f p.2 w : F)) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
  intro u hu
  exact ((mem_orthogonalNormalSpace_parametrization_iff hf).mp hu).2 w

end TauCeti.Manifold.Cone
