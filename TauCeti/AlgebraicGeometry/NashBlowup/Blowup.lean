/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic
public import TauCeti.AlgebraicGeometry.NashModification.Blowup

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.GenericallyInvertible
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
import TauCeti.AlgebraicGeometry.NashBlowup.BaseChange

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
(`TauCeti.AlgebraicGeometry.exteriorPowerNashCotangentIsoComap`).

Such a `φ` exists on every affine scheme of finite type over a Noetherian ring which is reduced with
dense smooth locus of dimension `d`, and its image contains a nonzerodivisor
(`TauCeti.AlgebraicGeometry.exists_exteriorPower_relativeDifferentials_hom_unit`). As Nash blowups
are local, this gives Nobile's theorem: over every affine open, the Nash blowup is the blowup of an
ideal containing a nonzerodivisor
(`TauCeti.AlgebraicGeometry.exists_nashBlowup_blowupPresentation`).

The hypotheses on `U` hold in the main case: if `X` is locally of finite type over a field (or
over a Noetherian ring), every open immersion into `X` is quasi-compact, and if `X` is reduced with
dense smooth locus of dimension `d`, its inclusion is scheme-theoretically dense.

These are the case `F = Ω_{X/R}`, `r = d` of the comparison of the Nash modification `N(X, F, r, U)`
with the blowup along the image ideal of a morphism `⋀ʳ F ⟶ 𝒪_X` injective over `U`
(`AlgebraicGeometry.Scheme.Modules.nashModificationPluckerBlowupIso`), which goes through the
Plücker form.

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
* `TauCeti.AlgebraicGeometry.exists_exteriorPower_relativeDifferentials_hom_unit`: on affine schemes
  a morphism `φ` as above exists, with a nonzerodivisor in its image.
* `TauCeti.AlgebraicGeometry.exists_nashBlowup_blowupPresentation`: over every affine open, the Nash
  blowup is the blowup of an ideal containing a nonzerodivisor.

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
  nashModificationPluckerBlowupIso _ d _ _ _ φ hφ

/-- The isomorphism `X* ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoBlowup_hom_blowupToBase [QuasiCompact (smoothLocusOfDim R X d).ι]
    [IsSchemeTheoreticallyDominant (smoothLocusOfDim R X d).ι] :
    (nashBlowupIsoBlowup R X d φ hφ).hom ≫ φ.imageIdealSheaf.blowupToBase =
      nashBlowupHom R X d :=
  nashModificationPluckerBlowupIso_hom_blowupToBase _ d _ _ _ φ hφ

/-- The inverse of the isomorphism `X* ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashBlowupIsoBlowup_inv_nashBlowupHom [QuasiCompact (smoothLocusOfDim R X d).ι]
    [IsSchemeTheoreticallyDominant (smoothLocusOfDim R X d).ι] :
    (nashBlowupIsoBlowup R X d φ hφ).inv ≫ nashBlowupHom R X d =
      φ.imageIdealSheaf.blowupToBase :=
  nashModificationPluckerBlowupIso_inv_nashModificationToBase _ d _ _ _ φ hφ

include hφ in
/-- **The ideal `I·𝒪_{X*}` is invertible.** If `φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` is injective over the smooth
locus of dimension `d`, whose inclusion is quasi-compact, then the inverse image on the Nash blowup
of the image ideal sheaf of `φ` is an effective Cartier ideal. -/
theorem isEffectiveCartier_comap_nashBlowupHom [QuasiCompact (smoothLocusOfDim R X d).ι] :
    (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).IsEffectiveCartier :=
  isEffectiveCartier_comap_nashModificationToBase_exteriorPower _ d _ _ _ φ hφ

/-- **The ideal `I·𝒪_{X*}` is the top exterior power of the Nash cotangent bundle.** If
`φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` is injective over the smooth locus of dimension `d`, whose inclusion is
quasi-compact, then `⋀ᵈ L`, for `L` the Nash cotangent bundle, is isomorphic to the inverse image on
the Nash blowup of the image ideal sheaf of `φ`, compatibly with the pullback of `φ`
(`exteriorPowerFiniteLocallyFree_exteriorPowerNashCotangentIsoComap_hom_sheafι`). -/
def exteriorPowerNashCotangentIsoComap [QuasiCompact (smoothLocusOfDim R X d).ι] :
    ((FiniteLocallyFreeSheaf.exteriorPower _ d).obj (nashCotangent R X d)).obj ≅
      (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheaf :=
  exteriorPowerNashModificationQuotientIsoComap _ d _ _ _ φ hφ

/-- The isomorphism `⋀ᵈ L ≅ I·𝒪_{X*}`, followed by the inclusion of `I·𝒪_{X*}` into the structure
sheaf, carries the top exterior power of the projection `ν^* Ω_{X/R} ⟶ L`, read through
`ν^* ⋀ᵈ Ω_{X/R} ≅ ⋀ᵈ ν^* Ω_{X/R}`, to the pullback of `φ`. -/
-- Only the unassociated form is a simp lemma: simp unfolds `(pullbackObjUnitIso _).hom` on the
-- right (`Scheme.Modules.pullbackObjUnitIso_hom`), so the simp linter rejects the `_assoc` form.
@[simp, reassoc]
theorem exteriorPowerFiniteLocallyFree_exteriorPowerNashCotangentIsoComap_hom_sheafι
    [QuasiCompact (smoothLocusOfDim R X d).ι] :
    (pullbackExteriorPowerComparison (nashBlowupHom R X d) d).app (X.relativeDifferentials R) ≫
        (nashCotangentπ R X d).exteriorPowerFiniteLocallyFree d ≫
        (exteriorPowerNashCotangentIsoComap R X d φ hφ).hom ≫
        (φ.imageIdealSheaf.comap (nashBlowupHom R X d)).sheafι =
      (pullback (nashBlowupHom R X d)).map φ ≫ (pullbackObjUnitIso (nashBlowupHom R X d)).hom :=
  exteriorPowerFiniteLocallyFree_exteriorPowerNashModificationQuotientIsoComap_hom_sheafι
    _ d _ _ _ φ hφ

section Existence

open scoped nonZeroDivisors

variable [IsNoetherianRing R] [IsReduced X] {d} (hX : Dense (smoothLocusOfDim R X d : Set X))

include hX

/-- **The top differentials map onto an ideal.** Let `X` be a reduced affine scheme of finite type
over a Noetherian ring `R`, with dense smooth locus of dimension `d`. Then there is a morphism
`φ : ⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` which is injective over that locus and whose image contains a
nonzerodivisor. -/
theorem exists_exteriorPower_relativeDifferentials_hom_unit [IsAffine X] :
    ∃ φ : (exteriorPower d).obj (X.relativeDifferentials R) ⟶ 𝟙_ X.Modules,
      Mono ((pullback (smoothLocusOfDim R X d).ι).map φ ≫
        (pullbackObjUnitIso (smoothLocusOfDim R X d).ι).hom) ∧
      ∃ s ∈ Γ(X, ⊤)⁰, s ∈ φ.imageIdealSheaf.ideal ⟨⊤, isAffineOpen_top X⟩ :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have hF := isFiniteLocallyFree_pullback_relativeDifferentials R (smoothLocusOfDim R X d).ι
  exists_hom_unit_mono_pullback_map _ _ hX (isFiniteLocallyFree_pullback_exteriorPower _ _ d hF)
    (rank_pullback_exteriorPower_eq_one _ _ hF
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d hF))

/-- **Nobile's theorem: the Nash blowup is locally the blowup of an ideal.** Let `X` be a reduced
scheme locally of finite type over a Noetherian ring `R`, with dense smooth locus of dimension `d`.
Every affine open `V` of `X` has a morphism `φ : ⋀ᵈ Ω_{V/R} ⟶ 𝒪_V` which is injective over the
smooth locus of dimension `d` and whose image contains a nonzerodivisor, such that the Nash blowup
of `X` over `V` is isomorphic to the blowup of `V` along the image ideal sheaf of `φ`. -/
theorem exists_nashBlowup_blowupPresentation {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ φ : (exteriorPower d).obj (V.toScheme.relativeDifferentials R) ⟶ 𝟙_ V.toScheme.Modules,
      Mono ((pullback (smoothLocusOfDim R V d).ι).map φ ≫
        (pullbackObjUnitIso (smoothLocusOfDim R V d).ι).hom) ∧
      (∃ s ∈ Γ(V, ⊤)⁰, s ∈ φ.imageIdealSheaf.ideal
        ⟨⊤, have : IsAffine V := hV; isAffineOpen_top V⟩) ∧
      ∃ e : (nashBlowupHom R X d ⁻¹ᵁ V).toScheme ≅ φ.imageIdealSheaf.blowup,
        e.hom ≫ φ.imageIdealSheaf.blowupToBase = nashBlowupHom R X d ∣_ V := by
  have : IsAffine V := hV
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : IsReduced V := isReduced_of_isOpenImmersion V.ι
  have hVd : Dense (smoothLocusOfDim R V d : Set V) :=
    dense_smoothLocusOfDim_of_isOpenImmersion V.ι hX
  have := Opens.isDominant_ι hVd
  have : IsSchemeTheoreticallyDominant (smoothLocusOfDim R V d).ι := .of_isDominant _
  obtain ⟨φ, hφ, hs⟩ := exists_exteriorPower_relativeDifferentials_hom_unit R V hVd
  refine ⟨φ, hφ, hs,
    (nashBlowupRestrictOpenIso R V d).symm ≪≫ nashBlowupIsoBlowup R V d φ hφ, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, nashBlowupIsoBlowup_hom_blowupToBase,
    nashBlowupRestrictOpenIso_inv_nashBlowupHom]

end Existence

end

end TauCeti.AlgebraicGeometry
