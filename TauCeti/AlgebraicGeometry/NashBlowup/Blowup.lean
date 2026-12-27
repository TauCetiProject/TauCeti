/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic
public import TauCeti.AlgebraicGeometry.NashModification.Blowup
public import TauCeti.AlgebraicGeometry.NashModification.Plucker

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product

/-!
# The Nash blowup as a blowup

Let `X` be a scheme locally of finite presentation over `Spec R`, let `d` be a natural number and
`U = X_sm^{(d)}` the smooth locus of dimension `d`, over which `⋀ᵈ Ω_{X/R}` is invertible. Let
`φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` be a morphism which is injective over `U`, so that `φ` maps `⋀ᵈ Ω_{X/R}`
onto its image ideal sheaf `I` (`AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf`) and is an
isomorphism onto `I` over `U`. If the inclusion of `U` is quasi-compact and scheme-theoretically
dense, then the Nash blowup `X*` is isomorphic over `X` to the blowup `Bl_I X`
(`TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup`). The ideal `I·𝒪_{X*}` is effective Cartier
(`TauCeti.AlgebraicGeometry.isEffectiveCartier_comap_nashBlowupHom`) and isomorphic to `⋀ᵈ L`, for
`L` the Nash cotangent bundle, compatibly with the pullback of `φ`
(`TauCeti.AlgebraicGeometry.exteriorPowerNashCotangentIsoComap`). Together with the local existence
of such a `φ`, which is not proved here, this gives Nobile's theorem that the Nash blowup is locally
the blowup of an ideal.

The hypotheses on `U` hold in the main case: if `X` is locally of finite type over a field (or
over a Noetherian ring), every open immersion into `X` is quasi-compact, and if `X` is reduced with
dense smooth locus of dimension `d`, its inclusion is scheme-theoretically dense.

The proof composes two isomorphisms over `X`. The Plücker form identifies `X*` with the Nash
modification `N(X, ⋀ᵈ Ω_{X/R}, 1, U)` of the top exterior power
(`AlgebraicGeometry.Scheme.Modules.nashModificationPluckerIso`), and the Nash modification of a
sheaf which is invertible over `U` is the blowup along the image ideal of a morphism to `𝒪_X`
injective over `U` (`AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso`). Under the first
isomorphism, `⋀ᵈ L` is the universal invertible quotient on `N(X, ⋀ᵈ Ω_{X/R}, 1, U)`
(`AlgebraicGeometry.Scheme.Modules.nashModificationPluckerQuotientIso`), which is the ideal of the
blowup (`AlgebraicGeometry.Scheme.Modules.nashModificationQuotientIsoComap`).

The injectivity of `φ` over `U` cannot be dropped: for nonempty `U` and `φ = 0`, the ideal is zero
and its blowup is empty, while `X*` contains `U`.

## Main definitions

* `TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup`: the isomorphism `X* ≅ Bl_I X` over `X`.
* `TauCeti.AlgebraicGeometry.exteriorPowerNashCotangentIsoComap`: the isomorphism
  `⋀ᵈ L ≅ I·𝒪_{X*}`.

## Main results

* `TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup_hom_blowupToBase` and
  `TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup_inv_nashBlowupHom`: the isomorphism lies over `X`.
* `TauCeti.AlgebraicGeometry.isEffectiveCartier_comap_nashBlowupHom`: the ideal `I·𝒪_{X*}` is
  effective Cartier.
* `exteriorPowerFiniteLocallyFree_exteriorPowerNashCotangentIsoComap_hom_sheafι`: under
  `⋀ᵈ L ≅ I·𝒪_{X*}`, the top exterior power of `ν^* Ω_{X/R} ⟶ L` is the pullback of `φ`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Theorem 1.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)
  (φ : (exteriorPower d).obj (X.relativeDifferentials R) ⟶ 𝟙_ X.Modules)
  (hφ : Mono ((pullback (smoothLocusOfDim R X d).ι).map φ ≫
    (pullbackObjUnitIso (smoothLocusOfDim R X d).ι).hom))

/-- **The Nash blowup is a blowup.** Let `φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` be injective over the smooth locus
of dimension `d`, whose inclusion is assumed quasi-compact and scheme-theoretically dense. Then the
Nash blowup `X*` is isomorphic over `X` to the blowup of `X` along the image ideal sheaf of `φ`. -/
def nashBlowupIsoBlowup [QuasiCompact (smoothLocusOfDim R X d).ι]
    [IsSchemeTheoreticallyDominant (smoothLocusOfDim R X d).ι] :
    nashBlowup R X d ≅ φ.imageIdealSheaf.blowup :=
  nashModificationPluckerIso _ d _ _ _ ≪≫ nashModificationBlowupIso _ _ _ _ φ hφ

/-- The isomorphism `X* ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoBlowup_hom_blowupToBase [QuasiCompact (smoothLocusOfDim R X d).ι]
    [IsSchemeTheoreticallyDominant (smoothLocusOfDim R X d).ι] :
    (nashBlowupIsoBlowup R X d φ hφ).hom ≫ φ.imageIdealSheaf.blowupToBase =
      nashBlowupHom R X d := by
  simp [nashBlowupIsoBlowup]

/-- The inverse of the isomorphism `X* ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoBlowup_inv_nashBlowupHom [QuasiCompact (smoothLocusOfDim R X d).ι]
    [IsSchemeTheoreticallyDominant (smoothLocusOfDim R X d).ι] :
    (nashBlowupIsoBlowup R X d φ hφ).inv ≫ nashBlowupHom R X d =
      φ.imageIdealSheaf.blowupToBase := by
  rw [Iso.inv_comp_eq, nashBlowupIsoBlowup_hom_blowupToBase]

include hφ in
/-- **The ideal `I·𝒪_{X*}` is invertible.** If `φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` is injective over the smooth
locus of dimension `d`, whose inclusion is quasi-compact, then the inverse image on the Nash blowup
of the image ideal sheaf of `φ` is an effective Cartier ideal. -/
theorem isEffectiveCartier_comap_nashBlowupHom [QuasiCompact (smoothLocusOfDim R X d).ι] :
    (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).IsEffectiveCartier := by
  have h := (isEffectiveCartier_comap_nashModificationToBase _ _ _ _ φ hφ).comap
    (nashModificationPluckerIso (X.relativeDifferentials R) d _
      (isFiniteLocallyFree_pullback_relativeDifferentials R _)
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)).hom
  rwa [← Scheme.IdealSheafData.comap_comp,
    nashModificationPluckerIso_hom_nashModificationToBase] at h

/-- The Nash cotangent bundle is the universal quotient on the Nash modification of `Ω_{X/R}`,
compatibly with the projections. -/
private theorem exists_iso_nashCotangentπ_comp_eq :
    ∃ e : nashCotangent R X d ≅ nashModificationQuotient (X.relativeDifferentials R) d
        (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_relativeDifferentials R _)
        (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _),
      nashCotangentπ R X d ≫ e.hom.hom = nashModificationQuotientπ _ d _ _ _ := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage
    (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)
    (nashBlowupHom R X d) (nashCotangentπ R X d) (rank_nashCotangent R X d)
    (nashModificationQuotientπ _ d _ _ _) (rank_nashModificationQuotient _ d _ _ _)
  exact ⟨ObjectProperty.isoMk _ e, he⟩

/-- The top exterior power of the projection onto the Nash cotangent bundle is the pullback along
the Plücker isomorphism of the projection onto the universal quotient of
`N(X, ⋀ᵈ Ω_{X/R}, 1, U)`. -/
@[reassoc]
private theorem exteriorPowerFiniteLocallyFree_nashCotangentπ_comp_hom :
    let hF := isFiniteLocallyFree_pullback_relativeDifferentials R (smoothLocusOfDim R X d).ι
    let hr := rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d hF
    (pullbackExteriorPowerComparison (nashBlowupHom R X d) d).app (X.relativeDifferentials R) ≫
        (nashCotangentπ R X d).exteriorPowerFiniteLocallyFree d ≫
        ((FiniteLocallyFreeSheaf.exteriorPower _ d).map
          (exists_iso_nashCotangentπ_comp_eq R X d).choose.hom).hom ≫
        (nashModificationPluckerQuotientIso _ d _ hF hr).hom =
      (pullbackCongr
          (nashModificationPluckerIso_hom_nashModificationToBase _ d _ hF hr).symm).hom.app _ ≫
        (pullbackComp (nashModificationPluckerIso _ d _ hF hr).hom _).inv.app _ ≫
        (pullback (nashModificationPluckerIso _ d _ hF hr).hom).map
          (nashModificationQuotientπ _ 1 _ _ _) := by
  intro hF hr
  rw [Hom.exteriorPowerFiniteLocallyFree_comp_exteriorPower_map_hom_assoc,
    (exists_iso_nashCotangentπ_comp_eq R X d).choose_spec]
  exact exteriorPowerFiniteLocallyFree_nashModificationPluckerQuotientIso_hom _ d _ hF hr

/-- **The ideal `I·𝒪_{X*}` is the top exterior power of the Nash cotangent bundle.** If
`φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` is injective over the smooth locus of dimension `d`, whose inclusion is
quasi-compact, then `⋀ᵈ L`, for `L` the Nash cotangent bundle, is isomorphic to the inverse image on
the Nash blowup of the image ideal sheaf of `φ`, compatibly with the pullback of `φ`
(`exteriorPowerFiniteLocallyFree_exteriorPowerNashCotangentIsoComap_hom_sheafι`). -/
def exteriorPowerNashCotangentIsoComap [QuasiCompact (smoothLocusOfDim R X d).ι] :
    ((FiniteLocallyFreeSheaf.exteriorPower _ d).obj (nashCotangent R X d)).obj ≅
      (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheaf :=
  let P := nashModificationPluckerIso (X.relativeDifferentials R) d (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_relativeDifferentials R _)
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)
  (ObjectProperty.ι _).mapIso ((FiniteLocallyFreeSheaf.exteriorPower _ d).mapIso
      (exists_iso_nashCotangentπ_comp_eq R X d).choose) ≪≫
    nashModificationPluckerQuotientIso _ d _ _ _ ≪≫
    (pullback P.hom).mapIso (nashModificationQuotientIsoComap _ _ _ _ φ hφ) ≪≫
    asIso (Scheme.IdealSheafData.pullbackSheafHom _ P.hom) ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf (by rw [← Scheme.IdealSheafData.comap_comp,
      nashModificationPluckerIso_hom_nashModificationToBase]))

/-- The isomorphism `⋀ᵈ L ≅ I·𝒪_{X*}`, followed by the inclusion of `I·𝒪_{X*}` into the structure
sheaf, carries the top exterior power of the projection `ν^* Ω_{X/R} ⟶ L`, read through
`ν^* ⋀ᵈ Ω_{X/R} ≅ ⋀ᵈ ν^* Ω_{X/R}`, to the pullback of `φ`. -/
@[reassoc]
theorem exteriorPowerFiniteLocallyFree_exteriorPowerNashCotangentIsoComap_hom_sheafι
    [QuasiCompact (smoothLocusOfDim R X d).ι] :
    (pullbackExteriorPowerComparison (nashBlowupHom R X d) d).app (X.relativeDifferentials R) ≫
        (nashCotangentπ R X d).exteriorPowerFiniteLocallyFree d ≫
        (exteriorPowerNashCotangentIsoComap R X d φ hφ).hom ≫
        (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheafι =
      (pullback (nashBlowupHom R X d)).map φ ≫ (pullbackObjUnitIso (nashBlowupHom R X d)).hom := by
  let hF := isFiniteLocallyFree_pullback_relativeDifferentials R (smoothLocusOfDim R X d).ι
  let hr := rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d hF
  let P := nashModificationPluckerIso (X.relativeDifferentials R) d _ hF hr
  let ν' := nashModificationToBase ((exteriorPower d).obj (X.relativeDifferentials R)) 1
    (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_exteriorPower _ _ d hF)
    (rank_pullback_exteriorPower_eq_one _ _ hF hr)
  have hP : P.hom ≫ ν' = nashBlowupHom R X d :=
    nashModificationPluckerIso_hom_nashModificationToBase _ d _ hF hr
  let I' := φ.imageIdealSheaf.comap ν'
  have hI : I'.comap P.hom = φ.imageIdealSheaf.comap (nashBlowupHom R X d) := by
    rw [← Scheme.IdealSheafData.comap_comp, hP]
  -- The inclusion of `I·𝒪_{X*}` is the pullback along the Plücker isomorphism of the inclusion of
  -- the inverse image ideal `I'` on `N(X, ⋀ᵈ Ω_{X/R}, 1, U)`.
  have hι : I'.pullbackSheafHom P.hom ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hI) ≫
        (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheafι =
      (pullback P.hom).map I'.sheafι ≫ (pullbackObjUnitIso P.hom).hom := by
    have h := Scheme.IdealSheafData.eqToHom_sheafιUnit hI
    rw [Scheme.IdealSheafData.sheafιUnit_def, Scheme.IdealSheafData.sheafιUnit_def] at h
    exact (congrArg (_ ≫ ·) h).trans (I'.pullbackSheafHom_sheafι P.hom)
  have hq := nashModificationQuotientπ_nashModificationQuotientIsoComap_hom_sheafι
    ((exteriorPower d).obj (X.relativeDifferentials R)) (smoothLocusOfDim R X d)
    (isFiniteLocallyFree_pullback_exteriorPower _ _ d hF)
    (rank_pullback_exteriorPower_eq_one _ _ hF hr) φ hφ
  have key := pullback_map_comp_pullbackObjUnitIso P.hom ν' hP φ
  rw [← hq, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hι] at key
  -- Read the inclusion as a morphism to the monoidal unit, so that `simp` can reassociate.
  let s : (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheaf ⟶ 𝟙_ (nashBlowup R X d).Modules :=
    (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheafι
  change _ ≫ _ ≫ _ ≫ s = _
  change _ ≫ _ ≫ _ ≫ _ ≫ s = _ at key
  simp only [exteriorPowerNashCotangentIsoComap, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    eqToIso.hom, ObjectProperty.ι_map, Category.assoc]
  refine (exteriorPowerFiniteLocallyFree_nashCotangentπ_comp_hom_assoc R X d _).trans ?_
  refine (congrArg (_ ≫ _ ≫ ·) key).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((pullbackComp P.hom ν' ≪≫ pullbackCongr hP).inv_hom_id_app_assoc _ _)

end

end TauCeti.AlgebraicGeometry
