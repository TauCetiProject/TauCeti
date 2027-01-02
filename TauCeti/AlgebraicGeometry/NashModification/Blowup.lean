/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.NashModification.Plucker
public import TauCeti.AlgebraicGeometry.NashModification.UniversalProperty

import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# The Nash modification is a blowup

Let `F` be a quasi-coherent sheaf on a scheme `X` which is invertible over an open `U`, and let
`φ : F ⟶ 𝒪_X` be a morphism to the structure sheaf whose restriction to `U` is injective. Write
`I` for the image ideal sheaf of `φ` (`AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf`), so
that `φ` is a surjection of `F` onto `I` which is an isomorphism over `U`. If the inclusion of `U`
is quasi-compact and scheme-theoretically dense, then the Nash modification `N = N(X, F, 1, U)` is
isomorphic over `X` to the blowup `Bl_I X` of `X` along `I`
(`AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso`), and on `N` the ideal `I·𝒪_N` is
the universal invertible quotient `L` of the pullback of `F`
(`AlgebraicGeometry.Scheme.Modules.nashModificationQuotientIsoComap`).

Both morphisms come from universal properties, and so do the identities between them.

* *From the blowup to `N`.* On `Bl_I X`, with projection `π`, the image ideal of the pullback of
  `φ` is `I·𝒪_{Bl_I X}` (`AlgebraicGeometry.Scheme.Modules.Hom.imageIdealSheaf_pullback`), which
  is effective Cartier, hence invertible. So the pullback of `φ` is a surjection of `π^* F` onto an
  invertible sheaf. As `U` is scheme-theoretically dense in `X`, its inverse image `π⁻¹(U)` is
  scheme-theoretically dense in `Bl_I X`
  (`AlgebraicGeometry.Scheme.IdealSheafData.isSchemeTheoreticallyDominant_preimage_blowupToBase`),
  and the universal property of the Nash modification gives a morphism `Bl_I X ⟶ N` over `X`.
* *From `N` to the blowup.* On `N`, with projection `ν` and universal quotient `q : ν^* F ⟶ L`,
  the pullback `ν^* F ⟶ 𝒪_N` of `φ` kills the kernel of `q`, as it does so over the dense part
  `U` of `N`, where `q` is an isomorphism, and morphisms into the finite locally free `𝒪_N` are
  determined there (`AlgebraicGeometry.Scheme.Modules.hom_ext_of_pullback_map_eq`). The induced
  `L ⟶ 𝒪_N` is injective by the same argument, since over `U` it is `φ|_U`. Hence `I·𝒪_N`, its
  image, is isomorphic to `L` and effective Cartier, and the universal property of the blowup
  gives a morphism `N ⟶ Bl_I X` over `X`.
* The two composites are morphisms over `X` to `N` and to `Bl_I X`, so they are identities by the
  uniqueness parts of the two universal properties.

If `F` is instead locally free of rank `r` over `U`, the same results hold for a morphism
`φ : ⋀ʳ F ⟶ 𝒪_X` whose restriction to `U` is injective. The Plücker form identifies `N(X, F, r, U)`
with the Nash modification `N(X, ⋀ʳ F, 1, U)` of the top exterior power, which is invertible over
`U` (`AlgebraicGeometry.Scheme.Modules.nashModificationPluckerIso`). So `N = N(X, F, r, U)` is
isomorphic over `X` to `Bl_I X`
(`AlgebraicGeometry.Scheme.Modules.nashModificationPluckerBlowupIso`), and on it the ideal `I·𝒪_N`
is the top exterior power `⋀ʳ L` of the universal quotient `L`
(`AlgebraicGeometry.Scheme.Modules.exteriorPowerNashModificationQuotientIsoComap`).

The injectivity of `φ` over `U` cannot be dropped: for nonempty `U` and `φ = 0`, the ideal is zero
and its blowup is empty, while `N` contains `U`. Neither can the density of `U`: for `X` the
disjoint union of two points, `U` one of them, `F = 𝒪_X` and `φ` the identity, the ideal is the unit
ideal and its blowup is `X`, while `N` is the closure of `U`, a single point.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso`: the isomorphism
  `N(X, F, 1, U) ≅ Bl_I X` over `X`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientIsoComap`: the universal invertible
  quotient on `N(X, F, 1, U)` is the ideal `I·𝒪_N`, compatibly with the pullback of `φ`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerBlowupIso`: in rank `r`, the isomorphism
  `N(X, F, r, U) ≅ Bl_I X` over `X`, for `I` the image ideal of `φ : ⋀ʳ F ⟶ 𝒪_X`.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerNashModificationQuotientIsoComap`: in rank `r`, the
  isomorphism `⋀ʳ L ≅ I·𝒪_N`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEffectiveCartier_comap_nashModificationToBase`: the ideal
  `I·𝒪_N` is effective Cartier.
* `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso_hom_blowupToBase` and
  `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso_inv_nashModificationToBase`: the
  isomorphism lies over `X`.
* `AlgebraicGeometry.Scheme.Modules.isEffectiveCartier_comap_nashModificationToBase_exteriorPower`:
  the ideal `I·𝒪_N` is effective Cartier in rank `r`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerBlowupIso_hom_blowupToBase` and
  `AlgebraicGeometry.Scheme.Modules.nashModificationPluckerBlowupIso_inv_nashModificationToBase`:
  the isomorphism in rank `r` lies over `X`.
* `exteriorPowerFiniteLocallyFree_exteriorPowerNashModificationQuotientIsoComap_hom_sheafι`: under
  `⋀ʳ L ≅ I·𝒪_N`, the top exterior power of the universal quotient map is the pullback of `φ`.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Theorem 1.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

section RankOne

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens)
  (hF : isFiniteLocallyFree U ((pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(pullback U.ι).obj F, hF⟩ x = 1)
  (φ : F ⟶ 𝟙_ X.Modules) (hφ : Mono ((pullback U.ι).map φ ≫ (pullbackObjUnitIso U.ι).hom))

/-! ### From the blowup to the Nash modification -/

/-- On the blowup, the image ideal of the pullback of `φ` is the effective Cartier ideal
`I·𝒪_{Bl_I X}`. -/
private theorem isEffectiveCartier_imageIdealSheaf_pullback_blowupToBase :
    ((pullback φ.imageIdealSheaf.blowupToBase).map φ ≫
      (pullbackObjUnitIso φ.imageIdealSheaf.blowupToBase).hom).imageIdealSheaf.IsEffectiveCartier :=
  Hom.imageIdealSheaf_pullback φ _ ▸
    φ.imageIdealSheaf.isEffectiveCartier_comap_blowupToBase

/-- The invertible quotient `I·𝒪_{Bl_I X}` of the pullback of `F` to the blowup, as a finite locally
free sheaf. -/
private abbrev blowupQuotient : FiniteLocallyFreeSheaf φ.imageIdealSheaf.blowup :=
  (InvertibleSheaf.toFiniteLocallyFree _).obj
    (isEffectiveCartier_imageIdealSheaf_pullback_blowupToBase F φ).toInvertibleSheaf

/-- The surjection of the pullback of `F` to the blowup onto `I·𝒪_{Bl_I X}`. -/
private abbrev blowupQuotientπ :
    (pullback φ.imageIdealSheaf.blowupToBase).obj F ⟶ (blowupQuotient F φ).obj :=
  Hom.toImageIdealSheaf _ ≫ eqToHom (IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj
    (isEffectiveCartier_imageIdealSheaf_pullback_blowupToBase F φ)).symm

/-! ### From the Nash modification to the blowup -/

/-- On the Nash modification, the pullback of `φ` kills the kernel of the universal quotient, as it
does so over `U`, where the universal quotient is an isomorphism. -/
private theorem kernel_ι_nashModificationQuotientπ_comp_eq_zero [QuasiCompact U.ι] :
    kernel.ι (nashModificationQuotientπ F 1 U hF hr) ≫
      (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom = 0 :=
  (toNashModification F 1 U hF hr).kernel_ι_comp_eq_zero_of_mono_pullback_map
    (ObjectProperty.prop_unit (isFiniteLocallyFree _)) _ _

/-- The factorization `L ⟶ 𝒪_N` of the pullback of `φ` through the universal quotient. -/
private def nashModificationQuotientToUnit [QuasiCompact U.ι] :
    (nashModificationQuotient F 1 U hF hr).obj ⟶ 𝟙_ (nashModification F 1 U hF hr).Modules :=
  Abelian.epiDesc _ _ (kernel_ι_nashModificationQuotientπ_comp_eq_zero F U hF hr φ)

/-- The universal quotient followed by `L ⟶ 𝒪_N` is the pullback of `φ`. -/
private theorem nashModificationQuotientπ_comp_nashModificationQuotientToUnit
    [QuasiCompact U.ι] :
    nashModificationQuotientπ F 1 U hF hr ≫ nashModificationQuotientToUnit F U hF hr φ =
      (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom :=
  Abelian.comp_epiDesc _ _ _

include hφ in
/-- The factorization `L ⟶ 𝒪_N` of the pullback of `φ` is injective: over `U` it is `φ|_U`. -/
private theorem mono_nashModificationQuotientToUnit [QuasiCompact U.ι] :
    Mono (nashModificationQuotientToUnit F U hF hr φ) := by
  set ν := nashModificationToBase F 1 U hF hr
  set j := toNashModification F 1 U hF hr
  set q := nashModificationQuotientπ F 1 U hF hr
  set e := nashModificationQuotientToUnit F U hF hr φ
  -- As `j ≫ ν` is the inclusion of `U`, the pullback along `j` of the pullback `ν^* F ⟶ 𝒪_N` of `φ`
  -- is `φ|_U` up to the comparison isomorphisms of pullbacks.
  have := mono_pullback_map_comp_pullbackObjUnitIso j ν
    (toNashModification_nashModificationToBase F 1 U hF hr) φ
  have : Mono ((pullback j).map e) := by
    rw [← IsIso.inv_hom_id_assoc ((pullback j).map q) ((pullback j).map e), ← Functor.map_comp,
      nashModificationQuotientπ_comp_nashModificationQuotientToUnit]
    infer_instance
  exact j.mono_of_mono_pullback_map (nashModificationQuotient F 1 U hF hr).property e

/-- The factorization `L ⟶ 𝒪_N` of the pullback of `φ` has the image ideal `I·𝒪_N`. -/
private theorem imageIdealSheaf_nashModificationQuotientToUnit [QuasiCompact U.ι] :
    (nashModificationQuotientToUnit F U hF hr φ).imageIdealSheaf =
      φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr) := by
  rw [← Hom.imageIdealSheaf_pullback,
    ← nashModificationQuotientπ_comp_nashModificationQuotientToUnit,
    Hom.imageIdealSheaf_comp_of_epi]

include hφ in
/-- **The ideal `I·𝒪_N` is invertible.** If `φ : F ⟶ 𝒪_X` is injective over `U`, whose inclusion is
quasi-compact, then the inverse image on the Nash modification `N(X, F, 1, U)` of the image ideal
sheaf of `φ` is an effective Cartier ideal. -/
theorem isEffectiveCartier_comap_nashModificationToBase [QuasiCompact U.ι] :
    (φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr)).IsEffectiveCartier := by
  have := mono_nashModificationQuotientToUnit F U hF hr φ hφ
  rw [← imageIdealSheaf_nashModificationQuotientToUnit]
  exact InvertibleSheaf.isEffectiveCartier_imageIdealSheaf ⟨_,
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr
      (rank_nashModificationQuotient F 1 U hF hr)⟩ _

/-- **The Nash modification of a rank-one sheaf is a blowup.** Let `F` be invertible over an open
`U` whose inclusion is quasi-compact and scheme-theoretically dense, and let `φ : F ⟶ 𝒪_X` be
injective over `U`. Then the Nash modification `N(X, F, 1, U)` is isomorphic over `X` to the blowup
of `X` along the image ideal sheaf of `φ`. The isomorphism and its inverse are the lifts given by
the universal properties of the blowup and of the Nash modification. -/
def nashModificationBlowupIso [QuasiCompact U.ι] [IsSchemeTheoreticallyDominant U.ι] :
    nashModification F 1 U hF hr ≅ φ.imageIdealSheaf.blowup :=
  let ν := nashModificationToBase F 1 U hF hr
  let π := φ.imageIdealSheaf.blowupToBase
  let a := nashModificationLift F 1 U hF hr π (blowupQuotientπ F φ)
    (InvertibleSheaf.rank_toFiniteLocallyFree_apply _)
  let b := φ.imageIdealSheaf.blowupLift ν
    (isEffectiveCartier_comap_nashModificationToBase F U hF hr φ hφ)
  have hb : b ≫ π = ν := IdealSheafData.blowupLift_blowupToBase _ _ _
  have ha : a ≫ ν = π := nashModificationLift_toBase ..
  { hom := b
    inv := a
    hom_inv_id := nashModification_hom_ext F 1 U hF hr ν
      (by rw [Category.assoc, ha, hb]) (Category.id_comp _)
    inv_hom_id := φ.imageIdealSheaf.blowup_hom_ext
      (by rw [Category.assoc, hb, ha, Category.id_comp])
      (by rw [Category.assoc, hb, ha]
          exact φ.imageIdealSheaf.isEffectiveCartier_comap_blowupToBase) }

/-- The isomorphism `N(X, F, 1, U) ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationBlowupIso_hom_blowupToBase [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] :
    (nashModificationBlowupIso F U hF hr φ hφ).hom ≫ φ.imageIdealSheaf.blowupToBase =
      nashModificationToBase F 1 U hF hr :=
  IdealSheafData.blowupLift_blowupToBase _ _ _

/-- The inverse of the isomorphism `N(X, F, 1, U) ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationBlowupIso_inv_nashModificationToBase [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] :
    (nashModificationBlowupIso F U hF hr φ hφ).inv ≫ nashModificationToBase F 1 U hF hr =
      φ.imageIdealSheaf.blowupToBase := by
  rw [Iso.inv_comp_eq, nashModificationBlowupIso_hom_blowupToBase]

/-- **The universal quotient is the ideal `I·𝒪_N`.** On the Nash modification `N(X, F, 1, U)`, the
universal invertible quotient `L` of the pullback of `F` is isomorphic to the inverse image of the
image ideal sheaf of `φ`, compatibly with the pullback of `φ`
(`nashModificationQuotientπ_nashModificationQuotientIsoComap_hom_sheafι`). -/
def nashModificationQuotientIsoComap [QuasiCompact U.ι] :
    (nashModificationQuotient F 1 U hF hr).obj ≅
      (φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr)).sheaf :=
  have := mono_nashModificationQuotientToUnit F U hF hr φ hφ
  (nashModificationQuotientToUnit F U hF hr φ).imageIdealSheafIso ≪≫
    eqToIso (congrArg IdealSheafData.sheaf
      (imageIdealSheaf_nashModificationQuotientToUnit F U hF hr φ))

/-- The isomorphism of the universal quotient with `I·𝒪_N`, followed by the inclusion of `I·𝒪_N`
into the structure sheaf, carries the universal quotient map to the pullback of `φ`. -/
-- Only the unassociated form is a simp lemma: simp unfolds `(pullbackObjUnitIso _).hom` on the
-- right (`Scheme.Modules.pullbackObjUnitIso_hom`), so the simp linter rejects the `_assoc` form.
@[simp, reassoc]
theorem nashModificationQuotientπ_nashModificationQuotientIsoComap_hom_sheafι [QuasiCompact U.ι] :
    nashModificationQuotientπ F 1 U hF hr ≫ (nashModificationQuotientIsoComap F U hF hr φ hφ).hom ≫
        (φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr)).sheafι =
      (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom := by
  have := mono_nashModificationQuotientToUnit F U hF hr φ hφ
  have hι := IdealSheafData.eqToHom_sheafιUnit
    (imageIdealSheaf_nashModificationQuotientToUnit F U hF hr φ)
  rw [IdealSheafData.sheafιUnit_def, IdealSheafData.sheafιUnit_def] at hι
  refine Eq.trans ?_ (nashModificationQuotientπ_comp_nashModificationQuotientToUnit F U hF hr φ)
  simp only [nashModificationQuotientIsoComap, Iso.trans_hom, eqToIso.hom]
  -- The unit is presented both in `Scheme.Modules` and in `SheafOfModules`, so `rw` cannot
  -- reassociate these composites; the steps are applied as terms.
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hι).trans (Hom.imageIdealSheafIso_hom_ι _)))

end RankOne

/-! ### Rank `r`, through the Plücker form -/

section Plucker

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : isFiniteLocallyFree U ((pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(pullback U.ι).obj F, hF⟩ x = r)
  (φ : (exteriorPower r).obj F ⟶ 𝟙_ X.Modules)
  (hφ : Mono ((pullback U.ι).map φ ≫ (pullbackObjUnitIso U.ι).hom))

/-- **The Nash modification is a blowup.** Let `F` be locally free of rank `r` over an open `U`
whose inclusion is quasi-compact and scheme-theoretically dense, and let `φ : ⋀ʳ F ⟶ 𝒪_X` be
injective over `U`. Then the Nash modification `N(X, F, r, U)` is isomorphic over `X` to the blowup
of `X` along the image ideal sheaf of `φ`. -/
def nashModificationPluckerBlowupIso [QuasiCompact U.ι] [IsSchemeTheoreticallyDominant U.ι] :
    nashModification F r U hF hr ≅ φ.imageIdealSheaf.blowup :=
  nashModificationPluckerIso F r U hF hr ≪≫ nashModificationBlowupIso _ _ _ _ φ hφ

/-- The isomorphism `N(X, F, r, U) ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerBlowupIso_hom_blowupToBase [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] :
    (nashModificationPluckerBlowupIso F r U hF hr φ hφ).hom ≫ φ.imageIdealSheaf.blowupToBase =
      nashModificationToBase F r U hF hr := by
  simp [nashModificationPluckerBlowupIso]

/-- The inverse of the isomorphism `N(X, F, r, U) ≅ Bl_I X` lies over `X`. -/
@[reassoc (attr := simp)]
theorem nashModificationPluckerBlowupIso_inv_nashModificationToBase [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] :
    (nashModificationPluckerBlowupIso F r U hF hr φ hφ).inv ≫ nashModificationToBase F r U hF hr =
      φ.imageIdealSheaf.blowupToBase := by
  rw [Iso.inv_comp_eq, nashModificationPluckerBlowupIso_hom_blowupToBase]

include hφ in
/-- **The ideal `I·𝒪_N` is invertible in rank `r`.** If `φ : ⋀ʳ F ⟶ 𝒪_X` is injective over `U`,
whose inclusion is quasi-compact, then the inverse image on the Nash modification `N(X, F, r, U)` of
the image ideal sheaf of `φ` is an effective Cartier ideal. -/
theorem isEffectiveCartier_comap_nashModificationToBase_exteriorPower [QuasiCompact U.ι] :
    (φ.imageIdealSheaf.comap (nashModificationToBase F r U hF hr)).IsEffectiveCartier := by
  have h := (isEffectiveCartier_comap_nashModificationToBase _ _ _ _ φ hφ).comap
    (nashModificationPluckerIso F r U hF hr).hom
  rwa [← IdealSheafData.comap_comp, nashModificationPluckerIso_hom_nashModificationToBase] at h

/-- **The ideal `I·𝒪_N` is the top exterior power of the universal quotient.** If
`φ : ⋀ʳ F ⟶ 𝒪_X` is injective over `U`, whose inclusion is quasi-compact, then `⋀ʳ L`, for `L` the
universal rank-`r` quotient on `N(X, F, r, U)`, is isomorphic to the inverse image of the image
ideal sheaf of `φ`, compatibly with the pullback of `φ`
(`exteriorPowerFiniteLocallyFree_exteriorPowerNashModificationQuotientIsoComap_hom_sheafι`). -/
def exteriorPowerNashModificationQuotientIsoComap [QuasiCompact U.ι] :
    ((FiniteLocallyFreeSheaf.exteriorPower _ r).obj (nashModificationQuotient F r U hF hr)).obj ≅
      (φ.imageIdealSheaf.comap (nashModificationToBase F r U hF hr)).sheaf :=
  let P := nashModificationPluckerIso F r U hF hr
  nashModificationPluckerQuotientIso F r U hF hr ≪≫
    (pullback P.hom).mapIso (nashModificationQuotientIsoComap _ _ _ _ φ hφ) ≪≫
    asIso (IdealSheafData.pullbackSheafHom _ P.hom) ≪≫
    eqToIso (congrArg IdealSheafData.sheaf (by rw [← IdealSheafData.comap_comp,
      nashModificationPluckerIso_hom_nashModificationToBase]))

/-- The isomorphism `⋀ʳ L ≅ I·𝒪_N`, followed by the inclusion of `I·𝒪_N` into the structure sheaf,
carries the top exterior power of the universal quotient map `ν^* F ⟶ L`, read through
`ν^* ⋀ʳ F ≅ ⋀ʳ ν^* F`, to the pullback of `φ`. -/
-- Only the unassociated form is a simp lemma: simp unfolds `(pullbackObjUnitIso _).hom` on the
-- right (`Scheme.Modules.pullbackObjUnitIso_hom`), so the simp linter rejects the `_assoc` form.
@[simp, reassoc]
theorem exteriorPowerFiniteLocallyFree_exteriorPowerNashModificationQuotientIsoComap_hom_sheafι
    [QuasiCompact U.ι] :
    (pullbackExteriorPowerComparison (nashModificationToBase F r U hF hr) r).app F ≫
        (nashModificationQuotientπ F r U hF hr).exteriorPowerFiniteLocallyFree r ≫
        (exteriorPowerNashModificationQuotientIsoComap F r U hF hr φ hφ).hom ≫
        (φ.imageIdealSheaf.comap (nashModificationToBase F r U hF hr)).sheafι =
      (pullback (nashModificationToBase F r U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F r U hF hr)).hom := by
  let P := nashModificationPluckerIso F r U hF hr
  let ν := nashModificationToBase F r U hF hr
  let ν' := nashModificationToBase ((exteriorPower r).obj F) 1 U
    (isFiniteLocallyFree_pullback_exteriorPower _ _ r hF)
    (rank_pullback_exteriorPower_eq_one _ _ hF hr)
  have hP : P.hom ≫ ν' = ν :=
    nashModificationPluckerIso_hom_nashModificationToBase F r U hF hr
  let I' := φ.imageIdealSheaf.comap ν'
  have hI : I'.comap P.hom = φ.imageIdealSheaf.comap ν := by
    rw [← IdealSheafData.comap_comp, hP]
  -- The inclusion of `I·𝒪_N` is the pullback along the Plücker isomorphism of the inclusion of
  -- the inverse image ideal `I'` on `N(X, ⋀ʳ F, 1, U)`.
  have hι : I'.pullbackSheafHom P.hom ≫ eqToHom (congrArg IdealSheafData.sheaf hI) ≫
        (φ.imageIdealSheaf.comap ν).sheafι =
      (pullback P.hom).map I'.sheafι ≫ (pullbackObjUnitIso P.hom).hom := by
    have h := IdealSheafData.eqToHom_sheafιUnit hI
    rw [IdealSheafData.sheafιUnit_def, IdealSheafData.sheafιUnit_def] at h
    -- The unit is presented both in `Scheme.Modules` and in `SheafOfModules`, so `rw` cannot
    -- rewrite with `h` inside this composite; the step is applied as a term.
    exact (congrArg (_ ≫ ·) h).trans (I'.pullbackSheafHom_sheafι P.hom)
  have hq := nashModificationQuotientπ_nashModificationQuotientIsoComap_hom_sheafι
    ((exteriorPower r).obj F) U (isFiniteLocallyFree_pullback_exteriorPower _ _ r hF)
    (rank_pullback_exteriorPower_eq_one _ _ hF hr) φ hφ
  have key := pullback_map_comp_pullbackObjUnitIso P.hom ν' hP φ
  rw [← hq, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hι] at key
  -- Read the inclusion as a morphism to the monoidal unit, so that `simp` can reassociate.
  let s : (φ.imageIdealSheaf.comap ν).sheaf ⟶ 𝟙_ (nashModification F r U hF hr).Modules :=
    (φ.imageIdealSheaf.comap ν).sheafι
  change _ ≫ _ ≫ _ ≫ s = _
  change _ ≫ _ ≫ _ ≫ _ ≫ s = _ at key
  simp only [exteriorPowerNashModificationQuotientIsoComap, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, eqToIso.hom, Category.assoc]
  refine (exteriorPowerFiniteLocallyFree_nashModificationPluckerQuotientIso_hom_assoc
    F r U hF hr _).trans ?_
  refine (congrArg (_ ≫ _ ≫ ·) key).trans ?_
  -- Both `pullbackCongr`s are `eqToIso`s, so the first is the inverse of the second.
  have hc : (pullbackCongr hP.symm).hom = (pullbackCongr hP).inv := rfl
  rw [hc, Iso.trans_hom, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app_assoc]

end Plucker

end

end AlgebraicGeometry.Scheme.Modules
