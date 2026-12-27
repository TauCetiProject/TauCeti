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
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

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
`L` the Nash cotangent bundle
(`TauCeti.AlgebraicGeometry.nonempty_exteriorPower_nashCotangent_iso_comap_nashBlowupHom`). This is
Nobile's theorem that the Nash blowup is locally the blowup of an ideal.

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

## Main results

* `TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup_hom_blowupToBase` and
  `TauCeti.AlgebraicGeometry.nashBlowupIsoBlowup_inv_nashBlowupHom`: the isomorphism lies over `X`.
* `TauCeti.AlgebraicGeometry.isEffectiveCartier_comap_nashBlowupHom`: the ideal `I·𝒪_{X*}` is
  effective Cartier.
* `TauCeti.AlgebraicGeometry.nonempty_exteriorPower_nashCotangent_iso_comap_nashBlowupHom`: the
  ideal `I·𝒪_{X*}` is isomorphic to `⋀ᵈ L`.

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

include hφ in
/-- **The ideal `I·𝒪_{X*}` is the top exterior power of the Nash cotangent bundle.** If
`φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` is injective over the smooth locus of dimension `d`, whose inclusion is
quasi-compact, then the inverse image on the Nash blowup of the image ideal sheaf of `φ` is
isomorphic to `⋀ᵈ L`, for `L` the Nash cotangent bundle. -/
theorem nonempty_exteriorPower_nashCotangent_iso_comap_nashBlowupHom
    [QuasiCompact (smoothLocusOfDim R X d).ι] :
    Nonempty (((FiniteLocallyFreeSheaf.exteriorPower _ d).obj (nashCotangent R X d)).obj ≅
      (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheaf) := by
  let hF := isFiniteLocallyFree_pullback_relativeDifferentials R (smoothLocusOfDim R X d).ι
  let hr := rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d hF
  let P := nashModificationPluckerIso (X.relativeDifferentials R) d _ hF hr
  -- The Nash cotangent bundle is the universal quotient on the Nash modification of `Ω_{X/R}`.
  obtain ⟨e, -, -⟩ := existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant_preimage
    (X.relativeDifferentials R) d _ hF hr (nashBlowupHom R X d) (nashCotangentπ R X d)
    (rank_nashCotangent R X d) (nashModificationQuotientπ _ d _ hF hr)
    (rank_nashModificationQuotient _ d _ hF hr)
  exact ⟨(ObjectProperty.ι _).mapIso
      ((FiniteLocallyFreeSheaf.exteriorPower _ d).mapIso (ObjectProperty.isoMk _ e)) ≪≫
    nashModificationPluckerQuotientIso _ d _ hF hr ≪≫
    (pullback P.hom).mapIso (nashModificationQuotientIsoComap _ _ _ _ φ hφ) ≪≫
    asIso (Scheme.IdealSheafData.pullbackSheafHom _ P.hom) ≪≫
    eqToIso (by rw [← Scheme.IdealSheafData.comap_comp,
      nashModificationPluckerIso_hom_nashModificationToBase])⟩

end

end TauCeti.AlgebraicGeometry
