/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme

/-!
# Polynomial maps between affine analytic models

Let `I` and `J` be ideals of `ℂ[X₀, …, Xₙ₋₁]` and `ℂ[Y₀, …, Yₘ₋₁]`. A morphism from the closed
analytic subspace of `I` to that of `J` which, on global sections, pulls polynomial classes back
along a ring map `φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` lies, as a morphism of affine analytic models, over the
morphism of spectra induced by `φ` (`TauCeti.ComplexAnalyticSpace.uliftMap_comp_toSpecQuotient`).
Such morphisms arise from holomorphic maps compatible with `φ`
(`TauCeti.ComplexAnalyticSpace.polynomialQuotientToSections_comp_Γ_map_map`), in particular from
the polynomial maps `TauCeti.ComplexAnalyticSpace.polynomialMapTop`. This covers both the
projection of the model of a basic open subset, which forgets the last coordinate, and the
morphisms of models induced by maps of finitely generated `ℂ`-algebras.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TopologicalSpace
open scoped Manifold ContDiff

universe u

variable {n m : ℕ}

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

variable {I : Ideal (MvPolynomial (Fin n) ℂ)} {J : Ideal (MvPolynomial (Fin m) ℂ)}

/-- **Morphisms of local models over morphisms of spectra.** A morphism from the closed analytic
subspace of `I` to that of `J` which, on global sections, pulls polynomial classes back along
`φ : ℂ[Y] ⧸ J → ℂ[X] ⧸ I` is, as a morphism of affine analytic models, compatible with the
comparisons and the morphism of spectra induced by `φ`. -/
theorem uliftMap_comp_toSpecQuotient
    (g : closedAnalyticSubspace (Ideal.toHolomorphic I) ⟶
      closedAnalyticSubspace (Ideal.toHolomorphic J))
    (φ : MvPolynomial (Fin m) ℂ ⧸ J →+* MvPolynomial (Fin n) ℂ ⧸ I)
    (hΓ : CommRingCat.ofHom (Ideal.polynomialQuotientToSections J) ≫ LocallyRingedSpace.Γ.map g.op =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (Ideal.polynomialQuotientToSections I)) :
    eqToHom (Ideal.toComplexAnalyticSpace_left.{u} I) ≫ LocallyRingedSpace.uliftMap.{u} g ≫
        eqToHom (Ideal.toComplexAnalyticSpace_left.{u} J).symm ≫
          (Ideal.toSpecQuotient.{u} J).left =
      (Ideal.toSpecQuotient.{u} I).left ≫
        Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ.ulift) := by
  rw [Ideal.toSpecQuotient_left, Ideal.toSpecQuotient_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have key := LocallyRingedSpace.uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap.{u, 0} g _ _ hΓ
  rw [← Spec.locallyRingedSpaceMap_comp]
  congr 1
  rw [Ideal.polynomialQuotientToLiftedSections_def, Ideal.polynomialQuotientToLiftedSections_def]
  -- `key` holds with the spectrum written as `Spec.locallyRingedSpaceObj` rather than as the
  -- underlying object of `Over.mk`, which agree by definition, so it is applied up to unfolding.
  refine key.trans ?_
  -- The remaining ring maps agree: the universe lift of `φ ≫ ψ` is the lift of `φ` followed by
  -- that of `ψ` (`CommRingCat.uliftFunctor_map_hom`). The composite `φ ≫ ψ` is typed with the
  -- global sections written as `Γ.obj` on one side and as the presheaf on `⊤` on the other, so it
  -- cannot be rewritten; `congr` closes the goal by unfolding `uliftFunctor.map` instead.
  congr 2

end TauCeti.ComplexAnalyticSpace
