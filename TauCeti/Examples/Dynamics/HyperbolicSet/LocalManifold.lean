/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Linear
public import TauCeti.Dynamics.HyperbolicSet.LocalManifold.Existence

/-!
# Local stable manifolds of linear hyperbolic fixed points

The fixed point `0` of a linear automorphism without complex eigenvalues of modulus one has families
of local stable and local unstable manifolds, by the general theorem for hyperbolic sets
`TauCeti.IsHyperbolicSet.exists_isLocalStableManifoldFamily`.
-/

public section

open scoped Manifold NNReal

namespace TauCeti

/-- A linear automorphism of a Euclidean space without complex eigenvalues of modulus one has local
stable and local unstable manifolds at the fixed point `0`. -/
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : F ≃L[ℝ] F) (hA : ∀ z ∈ (A : F →ₗ[ℝ] F).charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    ∃ (S : HyperbolicSplitting 𝓘(ℝ, F) (A.toContDiffDiffeomorph 1) {0})
      (g : Bundle.ContinuousRiemannianMetric F (TangentSpace 𝓘(ℝ, F) : F → Type _)) (r₀ : ℝ)
      (K C lam : ℝ≥0) (φ : ∀ x : ({0} : Set F), S.stable x → F),
      IsLocalStableManifoldFamily g.toRiemannianMetric S.mapsTo S.stable r₀ K C lam φ := by
  obtain ⟨S, g, r₀, K, C, lam, φ, -, h, -⟩ :=
    ((A.isHyperbolicSet_singleton_zero_iff).2 hA).exists_isLocalStableManifoldFamily
  exact ⟨S, g, r₀, K, C, lam, φ, h⟩

end TauCeti
