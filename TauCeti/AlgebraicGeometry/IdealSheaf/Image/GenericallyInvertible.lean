/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.HomExt
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Generically invertible sheaves map onto ideals

Let `X` be a reduced Noetherian affine scheme and `M` a quasi-coherent `𝒪_X`-module of finite type
which is invertible over a dense open `U`. This file constructs a morphism `φ : M ⟶ 𝒪_X` which is
injective over `U` and whose image ideal contains a nonzerodivisor
(`AlgebraicGeometry.Scheme.Modules.exists_hom_unit_mono_pullback_map`). So `M` modulo a subsheaf
which vanishes over `U` is an ideal of `𝒪_X`. When `X` is not affine such a morphism need not exist:
on the projective line, every morphism from `𝒪(1)` to the structure sheaf is zero.

Let `j : Spec Q ⟶ X` be the spectrum of the total ring of fractions `Q` of `Γ(X, ⊤)`. As `X` is
reduced and Noetherian, `Q` is a finite product of fields, the residue fields at the generic points
of `X`, which lie in `U`. So the invertible sheaf `j^* M` is trivial. A trivialization multiplied by
a common denominator of the images of finitely many generators of `M` comes from a morphism
`φ : M ⟶ 𝒪_X` (`AlgebraicGeometry.Scheme.Modules.exists_isIso_pullback_map_comp`). Since `j^* φ` is
an isomorphism and `j` is scheme-theoretically dominant, `φ` is injective wherever `M` is locally
free, and its image ideal generates the unit ideal of `Q`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isIso_pullback_map_comp`: a trivialization of a finitely
  presented module over a localization comes from a morphism to the structure sheaf, up to a unit.
* `AlgebraicGeometry.Scheme.Modules.exists_hom_unit_mono_pullback_map`: a quasi-coherent sheaf of
  finite type on a reduced Noetherian affine scheme which is invertible over a dense open `U` has a
  morphism to the structure sheaf which is injective over `U` and whose image contains a
  nonzerodivisor.
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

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
  -- The images in `Γ(Z, ⊤)` of the global sections of `M` under the trivialization.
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
  -- The pullback of `φ` is the trivialization multiplied by the denominator `s`.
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

/-- A flat morphism from the spectrum of an Artinian ring to a locally Noetherian scheme lands in
every dense open: its points go to generic points. -/
private theorem range_subset_of_dense {Q : CommRingCat.{u}} [IsArtinianRing Q] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (j : Spec Q ⟶ X) [Flat j] {U : X.Opens} (hU : Dense (U : Set X)) :
    Set.range j ⊆ U := by
  rintro _ ⟨z, rfl⟩
  have : DiscreteTopology (Spec Q) := inferInstanceAs (DiscreteTopology (PrimeSpectrum Q))
  refine U.genericPoints_subset_of_dense hU <|
    (Flat.generalizingMap j).mapsTo_genericPoints j.continuous <|
      TauCeti.mem_genericPoints_iff.mpr fun y hy ↦ hy.eq

/-- The morphism from the spectrum of a localization `Q` of `Γ(X, ⊤)` to an affine scheme `X` is, on
global functions, the localization. -/
private theorem isLocalization_appTop_SpecMap_isoSpec_inv {X : Scheme.{u}} [IsAffine X]
    (S : Submonoid Γ(X, ⊤)) (Q : Type u) [CommRing Q] [Algebra Γ(X, ⊤) Q] [IsLocalization S Q] :
    letI := (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Q)) ≫
      X.isoSpec.inv).appTop.hom.toAlgebra
    IsLocalization S Γ(Spec (.of Q), ⊤) := by
  let i : Γ(X, ⊤) ⟶ .of Q := CommRingCat.ofHom (algebraMap Γ(X, ⊤) Q)
  let := (Spec.map i ≫ X.isoSpec.inv).appTop.hom.toAlgebra
  have h : i ≫ (ΓSpecIso (.of Q)).inv = (Spec.map i ≫ X.isoSpec.inv).appTop := by
    rw [ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop]
    congr 1
    rw [← cancel_epi (ΓSpecIso Γ(X, ⊤)).hom, Iso.hom_inv_id, ← X.toSpecΓ_appTop,
      ← Scheme.Hom.comp_appTop, isoSpec_inv_toSpecΓ, Scheme.Hom.id_appTop]
  exact IsLocalization.isLocalization_of_algEquiv S
    (AlgEquiv.ofCommutes (ΓSpecIso (.of Q)).symm.commRingCatIsoToRingEquiv fun a ↦ congr($h a))

/-- Let `j : Z ⟶ X` be a morphism of affine schemes which on global functions is the localization at
a submonoid `S`. If a morphism to the structure sheaf of `X` becomes an isomorphism on `Z`, then its
image ideal meets `S`. -/
private theorem exists_mem_imageIdealSheaf_ideal_of_isIso_pullback {Z X : Scheme.{u}} [IsAffine X]
    [IsAffine Z] (j : Z ⟶ X) (S : Submonoid Γ(X, ⊤))
    (hS : letI := j.appTop.hom.toAlgebra; IsLocalization S Γ(Z, ⊤))
    {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ 𝟙_ X.Modules)
    [IsIso ((pullback j).map φ ≫ (pullbackObjUnitIso j).hom)] :
    ∃ s ∈ S, s ∈ φ.imageIdealSheaf.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  set I := φ.imageIdealSheaf.ideal ⟨⊤, isAffineOpen_top X⟩
  have hI : φ.imageIdealSheaf = IdealSheafData.ofIdealTop I :=
    (IdealSheafData.equivOfIsAffine.symm_apply_apply φ.imageIdealSheaf).symm
  -- The image ideal generates the unit ideal of `Γ(Z, ⊤)`.
  have htop : IdealSheafData.ofIdealTop (I.map j.appTop.hom) = ⊤ := by
    rw [← IdealSheafData.comap_ofIdealTop, ← hI, ← Hom.imageIdealSheaf_pullback,
      Hom.imageIdealSheaf_eq_top_iff]
    infer_instance
  have hmap : I.map j.appTop.hom = ⊤ :=
    IdealSheafData.equivOfIsAffine.symm.injective
      (htop.trans (IdealSheafData.ofIdealTop_top (X := Z)).symm)
  let := j.appTop.hom.toAlgebra
  have hdisj := mt (IsLocalization.map_algebraMap_ne_top_iff_disjoint S Γ(Z, ⊤) I).mpr
    (not_not.mpr hmap)
  obtain ⟨s, hs, hsI⟩ := Set.not_disjoint_iff.mp hdisj
  exact ⟨s, hs, hsI⟩

/-- **Generically invertible sheaves map onto ideals.** Let `X` be a reduced Noetherian affine
scheme and `M` a quasi-coherent sheaf of finite type which is invertible over a dense open `U`. Then
there is a morphism `φ : M ⟶ 𝒪_X` which is injective over `U` and whose image contains a
nonzerodivisor. -/
theorem exists_hom_unit_mono_pullback_map {X : Scheme.{u}} [IsAffine X] [IsLocallyNoetherian X]
    [IsReduced X] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (U : X.Opens)
    (hU : Dense (U : Set X)) (hM : isFiniteLocallyFree U ((pullback U.ι).obj M))
    (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(pullback U.ι).obj M, hM⟩ x = 1) :
    ∃ φ : M ⟶ 𝟙_ X.Modules, Mono ((pullback U.ι).map φ ≫ (pullbackObjUnitIso U.ι).hom) ∧
      ∃ s ∈ Γ(X, ⊤)⁰, s ∈ φ.imageIdealSheaf.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  let A := Γ(X, ⊤)
  let Q := FractionRing A
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsArtinianRing Q := IsFractionRing.isArtinianRing_of_isReduced A Q
  let i : A ⟶ .of Q := CommRingCat.ofHom (algebraMap A Q)
  let j : Spec (.of Q) ⟶ X := Spec.map i ≫ X.isoSpec.inv
  have : IsArtinianRing (CommRingCat.of Q) := this
  have : Flat (Spec.map i) := Flat.SpecMap_iff.mpr <|
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Q A⁰)
  have : IsSchemeTheoreticallyDominant (Spec.map i) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff i).mpr (IsFractionRing.injective A Q)
  -- On global functions, `j` is the localization `A → Q`.
  have hS : letI := j.appTop.hom.toAlgebra; IsLocalization A⁰ Γ(Spec (.of Q), ⊤) :=
    isLocalization_appTop_SpecMap_isoSpec_inv A⁰ Q
  -- The points of `Spec Q` go to generic points of `X`, which lie in `U`.
  let j' : Spec (.of Q) ⟶ U := IsOpenImmersion.lift U.ι j
    (by rw [Scheme.Opens.range_ι]; exact range_subset_of_dense j hU)
  have hj' : j' ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : QuasiCompact (j' ≫ U.ι) := by rw [hj']; infer_instance
  have : QuasiCompact j' := .of_comp j' U.ι
  -- So the pullback of `M` to `Spec Q` is invertible, hence trivial.
  let L : InvertibleSheaf (Spec (.of Q)) :=
    ⟨((FiniteLocallyFreeSheaf.pullback j').obj ⟨_, hM⟩).obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr fun z ↦ by
        rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hr]⟩
  obtain ⟨t⟩ := L.nonempty_iso_trivial_of_finite_maximalSpectrum
  let e : (pullback j).obj M ≅ 𝟙_ (Spec (.of Q)).Modules :=
    (pullbackComp j' U.ι ≪≫ pullbackCongr hj').symm.app M ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j' ⟨_, hM⟩).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso t ≪≫ InvertibleSheaf.trivialObjIsoUnit _
  have := M.finite_sections_of_isAffineOpen ⊤ (isAffineOpen_top X)
  have := Module.finitePresentation_of_finite A Γ(M, ⊤)
  obtain ⟨φ, hφ⟩ := exists_isIso_pullback_map_comp j A⁰ hS M e
  refine ⟨φ, ?_, exists_mem_imageIdealSheaf_ideal_of_isIso_pullback j A⁰ hS φ⟩
  -- Over `U`, injectivity can be checked after pullback to `Spec Q`.
  have : Mono ((pullback j').map ((pullback U.ι).map φ ≫ (pullbackObjUnitIso U.ι).hom) ≫
      (pullbackObjUnitIso j').hom) := by
    rw [pullback_map_comp_pullbackObjUnitIso j' U.ι hj']
    infer_instance
  have := mono_of_mono ((pullback j').map ((pullback U.ι).map φ ≫
    (pullbackObjUnitIso U.ι).hom)) (pullbackObjUnitIso j').hom
  exact j'.mono_of_mono_pullback_map hM _

end AlgebraicGeometry.Scheme.Modules
