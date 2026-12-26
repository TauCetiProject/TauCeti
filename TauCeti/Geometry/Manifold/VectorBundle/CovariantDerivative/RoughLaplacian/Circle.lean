/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

/-!
# The rough Laplacian on the round circle

Let `∇` be a smooth connection on a real vector bundle `V` over the unit circle `S¹ ⊂ ℂ`. The
rotation field `∂ₓ` (`TauCeti.circleRotationField`) spans every tangent line, has unit length and is
divergence free, so with the Levi-Civita connection of the round circle the rough Laplacian of a
smooth section is `∇*∇ s = -∇_{∂ₓ} ∇_{∂ₓ} s`. The connection need not be compatible with a metric
on `V`. For functions this is `Δ = ∂ₓ²`
(`TauCeti.laplaceBeltrami_eq_vectorFieldDerivation_circleRotationField`).

## Main results

* `CovariantDerivative.roughLaplacian_eq_neg_alongVectorField_circleRotationField`: on the circle,
  `∇*∇ s = -∇_{∂ₓ} ∇_{∂ₓ} s`.
-/

public section

open Bundle Metric Module TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

attribute [local instance] finrank_real_complex_fact'

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : sphere (0 : ℂ) 1 → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)] [∀ z, TopologicalSpace (V z)]
  [∀ z, IsTopologicalAddGroup (V z)] [∀ z, ContinuousSMul ℝ (V z)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **The rough Laplacian on the circle.** For a smooth connection on a real vector bundle over the
round circle, with the Levi-Civita connection on the tangent bundle, the rough Laplacian of a
smooth section is the negative second covariant derivative along the rotation field:
`∇*∇ s = -∇_{∂ₓ} ∇_{∂ₓ} s`. -/
theorem roughLaplacian_eq_neg_alongVectorField_circleRotationField
    (cov : _root_.CovariantDerivative (𝓡 1) F V) [ContMDiffCovariantDerivative cov ∞]
    (s : Cₛ^∞⟮𝓡 1; F, V⟯) (z : sphere (0 : ℂ) 1) :
    cov.roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1)) s z =
      -cov.alongVectorField circleRotationField (cov.alongVectorField circleRotationField s) z := by
  have h (y : sphere (0 : ℂ) 1) (v : TangentSpace (𝓡 1) y) :
      cov s y v = ⟪circleRotationField y, v⟫ • cov.alongVectorField circleRotationField s y := by
    conv_lhs => rw [eq_inner_circleRotationField_smul y v]
    rw [map_smul, alongVectorField_apply]
  rw [cov.roughLaplacian_eq_neg_divergence_smul_sub_of_apply_eq_inner_smul s.contMDiff
      circleRotationField.mdifferentiableAt
      (cov.alongVectorField circleRotationField s).mdifferentiableAt h,
    divergence_circleRotationField, neg_zero, zero_smul, zero_sub,
    alongVectorField_apply cov circleRotationField (cov.alongVectorField circleRotationField s)]

end CovariantDerivative
