/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.ChartIdeal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flatness and reducedness from the charts of a linear system

Let `L` be an invertible sheaf on a scheme `Y` over `Spec R`, with global sections `s j` whose
nonvanishing loci are affine and cover `Y`, and such that each chart map
`L.coordinateRingHom s c i` is surjective (here `c : R →+* Γ(Y, ⊤)` comes from the structure
morphism). Then the ring of the chart of `s i` is `MvPolynomial J R ⧸ ker`, so `Y` is flat over
`Spec R` when these quotients are flat `R`-modules, and `Y` is reduced when these kernels are
radical.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.flat_of_coordinateRingHom`: flatness from the charts.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isReduced_of_coordinateRingHom`: reducedness from the
  charts.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (`New.Variety.ThetaNull.flat_of_isChartPresentation`,
`New.Variety.ThetaNull.isReduced_of_isChartPresentation`).
-/

@[expose] public section

open CategoryTheory MvPolynomial

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry Scheme

variable {Y : Scheme.{0}} (L : InvertibleSheaf Y) {J : Type} (s : J → Γ(L.obj, ⊤))
  {R : CommRingCat.{0}} (f : Y ⟶ Spec R)

/-- The map `R →+* Γ(Y, ⊤)` of a scheme over `Spec R`. -/
noncomputable abbrev specCoeff : R →+* Γ(Y, ⊤) :=
  f.appTop.hom.comp (ΓSpecIso R).inv.hom

/-- On the chart of `s i`, the structure map to `Spec R` is given on global sections by the chart
map on constants. -/
theorem appTop_ι_comp (i : J) :
    ((L.obj.nonvanishingLocus (s i)).ι ≫ f).appTop.hom =
      ((L.coordinateRingHom s (specCoeff f) i).comp C).comp (ΓSpecIso R).hom.hom := by
  have key : ((L.obj.nonvanishingLocus (s i)).ι ≫ f).appTop = f.appTop ≫
      Y.presheaf.map (homOfLE le_top).op ≫ (L.obj.nonvanishingLocus (s i)).topIso.inv := by
    rw [Scheme.Hom.comp_appTop, Opens.ι_appTop, Opens.topIso_inv]
    congr 1
    -- both sides restrict from `⊤` to the chart, along morphisms of a preorder
    exact Y.presheaf.map_comp _ _
  ext r
  simp only [RingHom.comp_apply, coordinateRingHom_C, specCoeff]
  rw [Iso.hom_inv_id_apply, key]
  -- unfold the composite applied to `f.appTop r`
  rfl

/-- **Flatness from the charts.** If the nonvanishing loci of the `s i` are affine and cover `Y`,
the chart maps are surjective and their quotients are flat over `R`, then `Y` is flat over
`Spec R`. -/
theorem flat_of_coordinateRingHom (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hsurj : ∀ i, Function.Surjective (L.coordinateRingHom s (specCoeff f) i))
    (hflat : ∀ i,
      Module.Flat R (MvPolynomial J R ⧸ RingHom.ker (L.coordinateRingHom s (specCoeff f) i))) :
    Flat f := by
  have : IsZariskiLocalAtSource @AlgebraicGeometry.Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine IsZariskiLocalAtSource.of_iSup_eq_top _ hcover fun i ↦ ?_
  have : IsAffine (L.obj.nonvanishingLocus (s i)).toScheme := haff i
  rw [HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Flat), appTop_ι_comp]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso R).hom)) ?_
  -- the chart map on constants is the quotient map followed by an isomorphism
  have hC : (L.coordinateRingHom s (specCoeff f) i).comp C =
      (RingHom.quotientKerEquivOfSurjective (hsurj i)).toRingHom.comp (algebraMap R
        (MvPolynomial J R ⧸ RingHom.ker (L.coordinateRingHom s (specCoeff f) i))) := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk (hsurj i) (C r)).symm
  rw [hC]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 (hflat i))
    (RingHom.Flat.of_bijective (RingHom.quotientKerEquivOfSurjective (hsurj i)).bijective)

/-- **Reducedness from the charts.** If the nonvanishing loci of the `s i` are affine and cover
`Y`, the chart maps are surjective and their kernels are radical, then `Y` is reduced. -/
theorem isReduced_of_coordinateRingHom {S : CommRingCat.{0}} (c : S →+* Γ(Y, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (haff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (hsurj : ∀ i, Function.Surjective (L.coordinateRingHom s c i))
    (hrad : ∀ i, (RingHom.ker (L.coordinateRingHom s c i)).IsRadical) :
    IsReduced Y := by
  let 𝒰 : Y.OpenCover := Y.openCoverOfIsOpenCover (fun i ↦ L.obj.nonvanishingLocus (s i)) hcover
  have (i : J) : IsReduced (𝒰.X i) := by
    have : IsAffine (L.obj.nonvanishingLocus (s i)).toScheme := haff i
    have : _root_.IsReduced Γ((L.obj.nonvanishingLocus (s i)).toScheme, ⊤) :=
      have := (Ideal.isRadical_iff_quotient_reduced _).1 (hrad i)
      isReduced_of_injective (RingHom.quotientKerEquivOfSurjective (hsurj i)).symm.toRingHom
        (RingHom.quotientKerEquivOfSurjective (hsurj i)).symm.injective
    exact isReduced_of_isAffine_isReduced (L.obj.nonvanishingLocus (s i)).toScheme
  have : ∀ i : 𝒰.I₀, IsReduced (𝒰.X i) := this
  exact IsReduced.of_openCover Y 𝒰

end TauCeti.AlgebraicGeometry.InvertibleSheaf
