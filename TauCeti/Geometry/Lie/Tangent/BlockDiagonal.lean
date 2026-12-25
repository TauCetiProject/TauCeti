/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Lie.Tangent.Differential

/-!
# Differentials of block-diagonal maps on a product of groups

Let `φ : G₁ × G₂ → G` be a homomorphism, for instance the inclusion `(g, h) ↦ diag(g, h)` of
`GL_m × GL_n` in `GL_(m + n)`, and let `ρ`, `ρ₁`, `ρ₂` be functions on `G`, `G₁`, `G₂` with values
in normed spaces, for instance representations, such that `ρ(φ(g, h)) = j(ρ₁ g, ρ₂ h)` for a
continuous linear map `j`, for instance the inclusion of the block-diagonal matrices. Then the
differentials at the identity satisfy `dρ(dφ(X, Y)) = j(dρ₁ X, dρ₂ Y)`
(`MonoidHom.mvfderiv_groupLieAlgebraMap_prod`).
-/

public section

open scoped Manifold

namespace MonoidHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁]
  [Group G₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂]
  [Group G₂]
  {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V₁]
  [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂]

/-- **The differential of a block-diagonal map.** If `ρ(φ(g, h)) = j(ρ₁ g, ρ₂ h)` for a homomorphism
`φ : G₁ × G₂ → G` and a continuous linear map `j`, then `dρ(dφ X) = j(dρ₁ X₁, dρ₂ X₂)` for the
differentials at the identity. -/
theorem mvfderiv_groupLieAlgebraMap_prod (φ : G₁ × G₂ →* G)
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1) {ρ : G → V} (hρ : MDifferentiableAt I 𝓘(𝕜, V) ρ 1)
    {ρ₁ : G₁ → V₁} (hρ₁ : MDifferentiableAt I₁ 𝓘(𝕜, V₁) ρ₁ 1) {ρ₂ : G₂ → V₂}
    (hρ₂ : MDifferentiableAt I₂ 𝓘(𝕜, V₂) ρ₂ 1) (j : V₁ × V₂ →L[𝕜] V)
    (hj : ∀ g, ρ (φ g) = j (ρ₁ g.1, ρ₂ g.2)) (X : E₁ × E₂) :
    mvfderiv I ρ 1 (φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      j (mvfderiv I₁ ρ₁ 1 X.1, mvfderiv I₂ ρ₂ 1 X.2) := by
  have h₁ : HasMFDerivAt (I₁.prod I₂) 𝓘(𝕜, V₁) (fun g : G₁ × G₂ ↦ ρ₁ g.1) 1
      ((mfderiv I₁ 𝓘(𝕜, V₁) ρ₁ 1).comp (ContinuousLinearMap.fst 𝕜 E₁ E₂)) :=
    HasMFDerivAt.comp (1 : G₁ × G₂) hρ₁.hasMFDerivAt (hasMFDerivAt_fst (1 : G₁ × G₂))
  have h₂ : HasMFDerivAt (I₁.prod I₂) 𝓘(𝕜, V₂) (fun g : G₁ × G₂ ↦ ρ₂ g.2) 1
      ((mfderiv I₂ 𝓘(𝕜, V₂) ρ₂ 1).comp (ContinuousLinearMap.snd 𝕜 E₁ E₂)) :=
    HasMFDerivAt.comp (1 : G₁ × G₂) hρ₂.hasMFDerivAt (hasMFDerivAt_snd (1 : G₁ × G₂))
  have hr := ((j.comp (.inl 𝕜 V₁ V₂)).hasMFDerivAt.comp (1 : G₁ × G₂) h₁).add
    ((j.comp (.inr 𝕜 V₁ V₂)).hasMFDerivAt.comp (1 : G₁ × G₂) h₂)
  have hl : HasMFDerivAt (I₁.prod I₂) 𝓘(𝕜, V) (ρ ∘ φ) 1
      ((mfderiv I 𝓘(𝕜, V) ρ 1).comp (mfderiv (I₁.prod I₂) I φ 1)) := by
    have hρ' : HasMFDerivAt I 𝓘(𝕜, V) ρ (φ 1) (mfderiv I 𝓘(𝕜, V) ρ 1) := by
      rw [map_one φ]
      exact hρ.hasMFDerivAt
    exact hρ'.comp 1 hφ.hasMFDerivAt
  have hsplit (a : V₁) (b : V₂) : j (a, 0) + j (0, b) = j (a, b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h : (ρ ∘ φ : G₁ × G₂ → V) = fun g ↦ j (ρ₁ g.1, 0) + j (0, ρ₂ g.2) :=
    funext fun g ↦ (hj g).trans (hsplit _ _).symm
  rw [h] at hl
  refine (congrArg (mvfderiv I ρ 1) (φ.groupLieAlgebraMap_apply (I₁.prod I₂) X)).trans ?_
  -- The tangent spaces of the normed spaces are the spaces themselves by definition.
  exact (DFunLike.congr_fun (hasMFDerivAt_unique hl hr) X).trans (hsplit _ _)

end MonoidHom
