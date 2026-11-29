/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Ricci.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite ambient stability energies in Euclidean space

When the curvature, Dirichlet and weighted mass integrands are integrable, the ambient
inequalities with extended-real terms can be expressed using ordinary real integrals.
The normal Ricci trace vanishes for the standard Euclidean metric.
-/

public section

open Bundle CovariantDerivative MeasureTheory TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [MeasurableSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} {μ : Measure M} {ζ : F → ℝ}

local notation "cov" => leviCivitaConnection 𝓘(ℝ, F) F
local notation "G" => (fun x : M ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2)
/-- Euclidean ambient Ricci curvature vanishes, leaving the Dirichlet energy. -/
theorem ambientTestDirichletSubRicci_euclidean :
    ambientTestDirichletSubRicci (I := I) cov f μ ζ = ∫ x, G x ∂μ := by
  have hRic (x : M) : normalRicciTrace cov (I := I) f x = 0 := by
    rw [normalRicciTrace_eq_sum cov (stdOrthonormalBasis ℝ (orthogonalNormalSpace I 𝓘(ℝ, F) f x))]
    simp only [ricciTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
      Finset.sum_const_zero]
  simp only [ambientTestDirichletSubRicci_def, hRic, zero_mul, integral_zero, sub_zero]

end TauCeti
