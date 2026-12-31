/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Module.FinitePresentation

import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Clearing denominators in a trivialization of a quasi-coherent module

Let `X` be an affine scheme and `j : Z ⟶ X` a morphism which on global functions is the localization
at a submonoid `S`, for instance the spectrum of a localization of `Γ(X, ⊤)`
(`AlgebraicGeometry.Scheme.isLocalization_appTop_SpecMap_isoSpec_inv`). Let `M` be a quasi-coherent
module on `X` with finitely presented global sections. A trivialization `j^* M ≅ 𝒪_Z`, multiplied by
a common denominator of the images of finitely many generators of `M`, comes from a morphism
`M ⟶ 𝒪_X`. The denominator is a unit on `Z`, so the pullback of this morphism is again an
isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isIso_pullback_map_comp`: if `j^* M` is isomorphic to the
  structure sheaf, then such an isomorphism is the pullback of a morphism `M ⟶ 𝒪_X`.
-/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- **Clearing denominators in a trivialization.** Let `X` be affine and `j : Z ⟶ X` a morphism
which on global functions is the localization at a submonoid `S`. If `M` is a quasi-coherent module
on `X` with finitely presented global sections and `j^* M` is isomorphic to the structure sheaf,
then such an isomorphism can be chosen to be the pullback of a morphism `M ⟶ 𝒪_X`. -/
theorem exists_isIso_pullback_map_comp {Z X : Scheme.{u}} [IsAffine X] (j : Z ⟶ X)
    (S : Submonoid Γ(X, ⊤))
    (hS : letI := j.appTop.hom.toAlgebra; IsLocalization S Γ(Z, ⊤))
    (M : X.Modules) [M.IsQuasicoherent] [Module.FinitePresentation Γ(X, ⊤) Γ(M, ⊤)]
    (e : (pullback j).obj M ≅ 𝟙_ Z.Modules) :
    ∃ φ : M ⟶ 𝟙_ X.Modules, IsIso ((pullback j).map φ ≫ (pullbackObjUnitIso j).hom) := by
  let := j.appTop.hom.toAlgebra
  -- The images in `Γ(Z, ⊤)` of the global sections of `M` under the trivialization. The sections
  -- `Γ(𝟙_ Z.Modules, ⊤)` and the ring `Γ(Z, ⊤)`, with their addition and their actions of
  -- `Γ(X, ⊤)`, agree only after unfolding the unit module, so `rw` cannot match here and the
  -- additivity and linearity of `e.hom` are applied as terms.
  let ψ : Γ(M, ⊤) →ₗ[Γ(X, ⊤)] Γ(Z, ⊤) :=
    { toFun m := e.hom.app ⊤ (j.pullbackSections M ⊤ m)
      map_add' m n := by rw [map_add]; exact map_add _ _ _
      map_smul' r m := by
        rw [map_smulₛₗ]
        exact Hom.app_smul e.hom (j.app ⊤ r) _ }
  obtain ⟨φ₀, s, hs⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S
    (Algebra.linearMap Γ(X, ⊤) Γ(Z, ⊤)) ψ
  obtain ⟨φ, hφ⟩ := (M.affineSectionsHomEquiv (𝟙_ X.Modules)).surjective φ₀
  have : IsIso (globalSectionsSmul (𝟙_ Z.Modules) (j.appTop s)) :=
    isIso_globalSectionsSmul_of_isUnit _ (IsLocalization.map_units Γ(Z, ⊤) s)
  refine ⟨φ, ?_⟩
  -- The pullback of `φ` is the trivialization multiplied by the denominator `s`. As for `ψ`,
  -- sections of the unit modules are read as functions by unfolding, so the steps which cross this
  -- identification are applied as terms.
  have key : (pullback j).map φ ≫ (pullbackObjUnitIso j).hom =
      e.hom ≫ globalSectionsSmul (𝟙_ Z.Modules) (j.appTop s) := by
    refine pullback_hom_ext_of_isAffine j fun m ↦ ?_
    have hm : j.appTop (φ.app ⊤ m) = j.appTop s • e.hom.app ⊤ (j.pullbackSections M ⊤ m) := by
      have h := LinearMap.congr_fun hs m
      rw [← hφ, affineSectionsHomEquiv_apply] at h
      exact (congrArg _ (sectionsFunctor_map_hom_apply ⊤ φ m)).symm.trans h
    refine (Hom.comp_app_apply _ _ _).trans (.trans ?_ (Hom.comp_app_apply _ _ _).symm)
    rw [globalSectionsSmul_app_top_apply, ← hm]
    refine (congrArg ((pullbackObjUnitIso j).hom.app ⊤)
      (j.pullbackSections_naturality M ⊤ φ m)).trans ?_
    exact j.pullbackObjUnitIso_hom_app_pullbackSections ⊤ (φ.app ⊤ m)
  rw [key]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
