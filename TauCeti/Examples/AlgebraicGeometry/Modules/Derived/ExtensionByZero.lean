/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.MayerVietoris
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Checks for the extension-by-zero triangle

The empty open gives a zero first term and an invertible second map. Equal opens give a split
triangle. The generic open of a discrete valuation ring gives a counit that fails to be invertible
on the structure sheaf in degree zero.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Scheme.Modules

universe u w w'

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

example (U : X.Opens) (E : DerivedCategory X.Modules) :
    IsZero (derivedRestrictExtendByZeroTriangle U ⊥ E).obj₁ ∧
      IsIso (derivedRestrictExtendByZeroTriangle U ⊥ E).mor₂ := by
  let F := restrictExtendByZero (⊥ : X.Opens)
  let K := Q.objPreimage E
  have hK : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro n
    exact ((extendByZero (⊥ : X.Opens)).map_isZero
      (isZero_restrict_bot (K.X n))).eq_of_src _ _
  have h : IsZero (derivedRestrictExtendByZeroTriangle U ⊥ E).obj₁ := by
    rw [derivedRestrictExtendByZeroTriangle_obj₁, inf_bot_eq]
    exact (Q.map_isZero hK).of_iso (F.mapDerivedCategory.mapIso
      (Q.objObjPreimageIso E).symm ≪≫ F.mapDerivedCategoryFactors.app K)
  exact ⟨h, (Triangle.distinguished_iff_of_isZero₁ _ h).1
    (derivedRestrictExtendByZeroTriangle_distinguished U ⊥ E)⟩

example (U : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U U E).mor₃ = 0 := by
  apply Triangle.mor₃_eq_zero_of_epi₂ _
    (derivedRestrictExtendByZeroTriangle_distinguished U U E)
  rw [derivedRestrictExtendByZeroTriangle_mor₂]
  -- Either inclusion into the biproduct gives a section of the sum map.
  let a := (derivedRestrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ U)).app E
  let b := (derivedRestrictExtendByZeroMap (le_of_eq (sup_idem U))).app E
  have : IsIso a := ⟨⟨b, by simp [a, b], by simp [a, b]⟩⟩
  have : Epi (biprod.inl ≫ (derivedRestrictExtendByZeroCommSq U U E).shortComplex.g) := by
    simpa only [CommSq.shortComplex_g, biprod.inl_desc] using (inferInstance : Epi a)
  have : Epi (derivedRestrictExtendByZeroCommSq U U E).shortComplex.g := epi_of_epi biprod.inl _
  infer_instance

example (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing K] [Algebra R K] [IsFractionRing R K]
    [HasDerivedCategory.{w} (Spec (.of R)).Modules] :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    letI : IsOpenImmersion j := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
    let U := j.opensRange
    ∀ [HasDerivedCategory.{w'} U.toScheme.Modules],
      ¬ IsIso ((derivedExtendByZeroAdjunction U).counit.app
        ((singleFunctor _ 0).obj (SheafOfModules.unit (Spec (.of R)).ringCatSheaf))) := by
  dsimp only
  let : Field K := IsFractionRing.toField R
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : IsOpenImmersion j := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
  let U := j.opensRange
  let x := IsLocalRing.closedPoint R
  let M : (Spec (.of R)).Modules := SheafOfModules.unit (Spec (.of R)).ringCatSheaf
  let F := extendByZero U
  let G := restrictFunctor U.ι
  intro _ h
  have hx : x ∉ U := by
    obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
    let : IsLocalization.Away p K := hp.isLocalizationAway_fractionRing
    -- The carrier of the open image of the spectrum map is the range of prime ideal comap.
    change x ∉ Set.range (PrimeSpectrum.comap (algebraMap R K))
    rw [PrimeSpectrum.localization_away_comap_range K p]
    exact fun hw ↦ hw ((IsLocalRing.mem_maximalIdeal p).2 hp.not_isUnit)
  let N := SheafOfModules.unit U.toScheme.ringCatSheaf
  let eU := (G.mapDerivedCategorySingleFunctor 0).app M ≪≫
    (singleFunctor _ 0).mapIso (restrictUnitIso U.ι)
  let e' := F.mapDerivedCategory.mapIso eU ≪≫ (F.mapDerivedCategorySingleFunctor 0).app N
  let e₀ := e'.symm ≪≫ asIso ((derivedExtendByZeroAdjunction U).counit.app
    ((singleFunctor _ 0).obj M))
  let eM := (singleFunctor _ 0).preimageIso e₀
  have : Subsingleton ((F.obj N).presheaf.stalk x) :=
    subsingleton_stalk_extendByZero U _ hx
  have : Subsingleton (M.presheaf.stalk x) :=
    (eM.inv.stalkₗ_injective_of_mono x).subsingleton
  have : Subsingleton ((Spec (.of R)).presheaf.stalk x) :=
    (unitStalkLinearEquiv (X := Spec (.of R)) x).injective.subsingleton
  have hlocal : IsLocalRing ((Spec (.of R)).presheaf.stalk x) :=
    (Spec (.of R)).toLocallyRingedSpace.isLocalRing x
  have := hlocal.toNontrivial
  exact false_of_nontrivial_of_subsingleton ((Spec (.of R)).presheaf.stalk x)
