/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Inverse differentials in tangent coordinates

In fixed tangent charts, the derivative of the inverse of a diffeomorphism is the
inverse of the coordinate expression of the forward derivative, with source and
target charts interchanged.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}

/-- The inverse of the coordinate differential of a differentiable diffeomorphism
is the differential of its inverse in the exchanged tangent charts. -/
theorem Diffeomorph.inTangentCoordinates_mfderiv_inverse (φ : M ≃ₘ^n⟮I, J⟯ N)
    (hn : n ≠ 0) (x₀ x : M) :
    (inTangentCoordinates I J id φ (mfderiv I J φ) x₀ x).inverse =
      inTangentCoordinates J I id φ.symm (mfderiv J I φ.symm) (φ x₀) (φ x) := by
  have hD : (mfderiv I J φ x).inverse =
      (mfderiv J I φ.symm (φ x) : TangentSpace J (φ x) →L[𝕜] TangentSpace I x) := by
    let e := φ.mfderivToContinuousLinearEquiv (x := x) hn
    rw [← φ.mfderivToContinuousLinearEquiv_coe hn, ContinuousLinearMap.inverse_equiv]
    apply ContinuousLinearMap.ext
    intro v
    have he (w : TangentSpace I x) : e w = mfderiv I J φ x w :=
      DFunLike.congr_fun (φ.mfderivToContinuousLinearEquiv_coe hn) w
    exact e.injective ((e.apply_symm_apply v).trans
      ((he _).trans (φ.mfderiv_apply_mfderiv_symm_apply hn x v)).symm)
  simp only [inTangentCoordinates, id_eq, φ.symm_apply_apply]
  rw [← ContinuousLinearMap.inCoordinates_inverse, hD]
  congr 1
  exact (φ.symm_apply_apply x).symm
