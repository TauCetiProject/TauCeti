/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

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
  have hr₁ : MDifferentiableAt (I₁.prod I₂) 𝓘(𝕜, V₁) (ρ₁ ∘ Prod.fst) (1 : G₁ × G₂) :=
    MDifferentiableAt.comp (1 : G₁ × G₂) hρ₁ mdifferentiableAt_fst
  have hr₂ : MDifferentiableAt (I₁.prod I₂) 𝓘(𝕜, V₂) (ρ₂ ∘ Prod.snd) (1 : G₁ × G₂) :=
    MDifferentiableAt.comp (1 : G₁ × G₂) hρ₂ mdifferentiableAt_snd
  have h : ρ ∘ φ = j ∘ fun g ↦ ((ρ₁ ∘ Prod.fst) g, (ρ₂ ∘ Prod.snd) g) := funext hj
  have hd (v : TangentSpace (I₁.prod I₂) (1 : G₁ × G₂)) : mvfderiv (I₁.prod I₂) (ρ ∘ φ) 1 v =
      j (mvfderiv I₁ ρ₁ 1 v.1, mvfderiv I₂ ρ₂ 1 v.2) := by
    rw [h, j.mvfderiv_comp_apply (hr₁.prodMk_space hr₂), hr₁.mvfderiv_prodMk_apply hr₂,
      TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply, Prod.fst_one, Prod.snd_one]
  -- The Lie algebra of `G₁ × G₂` is the tangent space at `1`, which is `E₁ × E₂` by definition.
  exact ((congrArg (mvfderiv I ρ 1) (φ.groupLieAlgebraMap_apply (I₁.prod I₂) X)).trans
    (mvfderiv_comp_apply_of_eq 1 hρ hφ (map_one φ) X).symm).trans (hd X)

end MonoidHom
