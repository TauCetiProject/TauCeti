/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.AffineScheme.Localization
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.ClearDenominators
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.RingTheory.Localization.Reduced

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
    IdealSheafData.ext_of_isAffine (by simp [I])
  -- The image ideal generates the unit ideal of `Γ(Z, ⊤)`.
  have htop : IdealSheafData.ofIdealTop (I.map j.appTop.hom) = ⊤ := by
    rw [← IdealSheafData.comap_ofIdealTop, ← hI, ← Hom.imageIdealSheaf_pullback,
      Hom.imageIdealSheaf_eq_top_iff]
    infer_instance
  have hmap : I.map j.appTop.hom = ⊤ := by
    simpa using congr(($htop).ideal ⟨⊤, isAffineOpen_top Z⟩)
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
  -- The inverse image of `U` under the flat morphism `j` is dense, hence all of the discrete
  -- space `Spec Q`.
  have : DiscreteTopology (Spec (.of Q)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum Q))
  have hjU : Set.range j ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact (dense_discrete.mp (j.dense_preimage_of_flat hU)).ge (Set.mem_univ z)
  let j' : Spec (.of Q) ⟶ U := IsOpenImmersion.lift U.ι j
    (by rw [Scheme.Opens.range_ι]; exact hjU)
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
  have := mono_pullback_map_comp_pullbackObjUnitIso j' U.ι hj' φ
  exact j'.mono_of_mono_pullback_map hM _

end AlgebraicGeometry.Scheme.Modules
