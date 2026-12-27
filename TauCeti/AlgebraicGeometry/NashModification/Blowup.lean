/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.NashModification.UniversalProperty

import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# The Nash modification of a rank-one sheaf is a blowup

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
  invertible sheaf. The ideal `I·𝒪_U` is effective Cartier as well, being the image of the
  injection `φ|_U` of the invertible sheaf `F|_U`, so the inclusion of `U` lifts to the blowup, and
  the lift is scheme-theoretically dominant
  (`AlgebraicGeometry.Scheme.IdealSheafData.isSchemeTheoreticallyDominant_blowupLift`). It factors
  through `π⁻¹(U)`, which is therefore scheme-theoretically dense in `Bl_I X`, and the universal
  property of the Nash modification gives a morphism `Bl_I X ⟶ N` over `X`.
* *From `N` to the blowup.* On `N`, with projection `ν` and universal quotient `q : ν^* F ⟶ L`,
  the pullback `ν^* F ⟶ 𝒪_N` of `φ` kills the kernel of `q`, as it does so over the dense part
  `U` of `N`, where `q` is an isomorphism, and morphisms into the finite locally free `𝒪_N` are
  determined there (`AlgebraicGeometry.Scheme.Modules.hom_ext_of_pullback_map_eq`). The induced
  `L ⟶ 𝒪_N` is injective by the same argument, since over `U` it is `φ|_U`. Hence `I·𝒪_N`, its
  image, is isomorphic to `L` and effective Cartier, and the universal property of the blowup
  gives a morphism `N ⟶ Bl_I X` over `X`.
* The two composites are morphisms over `X` to `N` and to `Bl_I X`, so they are identities by the
  uniqueness parts of the two universal properties.

The injectivity of `φ` over `U` cannot be dropped: for nonempty `U` and `φ = 0`, the ideal is zero
and its blowup is empty, while `N` contains `U`. Neither can the density of `U`: for `X` the
disjoint union of two points, `U` one of them, `F = 𝒪_X` and `φ` the identity, the ideal is the unit
ideal and its blowup is `X`, while `N` is the closure of `U`, a single point.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso`: the isomorphism
  `N(X, F, 1, U) ≅ Bl_I X` over `X`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationQuotientIsoComap`: the universal invertible
  quotient on `N(X, F, 1, U)` is the ideal `I·𝒪_N`, compatibly with the pullback of `φ`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEffectiveCartier_comap_nashModificationToBase`: the ideal
  `I·𝒪_N` is effective Cartier.
* `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso_hom_blowupToBase` and
  `AlgebraicGeometry.Scheme.Modules.nashModificationBlowupIso_inv_nashModificationToBase`: the
  isomorphism lies over `X`.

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

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens)
  (hF : isFiniteLocallyFree U ((pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(pullback U.ι).obj F, hF⟩ x = 1)
  (φ : F ⟶ 𝟙_ X.Modules) (hφ : Mono ((pullback U.ι).map φ ≫ (pullbackObjUnitIso U.ι).hom))

include hF hr hφ in
/-- Over the open `U`, where `φ` is an injection of an invertible sheaf, the ideal `I·𝒪_U` is
effective Cartier. -/
private theorem isEffectiveCartier_comap_ι :
    (φ.imageIdealSheaf.comap U.ι).IsEffectiveCartier := by
  rw [← Hom.imageIdealSheaf_pullback]
  exact InvertibleSheaf.isEffectiveCartier_imageIdealSheaf
    ⟨_, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨_, hF⟩).mpr hr⟩ _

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

private theorem rank_blowupQuotient (x : φ.imageIdealSheaf.blowup) :
    (blowupQuotient F φ).rank x = 1 :=
  InvertibleSheaf.rank_toFiniteLocallyFree_apply _ x

include hF hr hφ in
/-- The inverse image of `U` in the blowup is scheme-theoretically dense: it contains the image of
the lift of the inclusion of `U`, which is scheme-theoretically dominant. -/
private theorem isSchemeTheoreticallyDominant_preimage_blowupToBase [QuasiCompact U.ι]
    [IsSchemeTheoreticallyDominant U.ι] :
    IsSchemeTheoreticallyDominant (φ.imageIdealSheaf.blowupToBase ⁻¹ᵁ U).ι := by
  have hc := isEffectiveCartier_comap_ι F U hF hr φ hφ
  have := φ.imageIdealSheaf.isSchemeTheoreticallyDominant_blowupLift U.ι hc
  have hrange : Set.range (φ.imageIdealSheaf.blowupLift U.ι hc) ⊆
      Set.range (φ.imageIdealSheaf.blowupToBase ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IdealSheafData.blowupLift_blowupToBase]
    exact x.property
  rw [← IsOpenImmersion.lift_fac _ _ hrange] at this
  exact .of_comp (IsOpenImmersion.lift _ _ hrange) _

/-! ### From the Nash modification to the blowup -/

include hφ in
/-- On the Nash modification, the pullback of `φ` factors through the universal quotient by an
injection into the structure sheaf. -/
private theorem exists_mono_nashModificationQuotientπ_comp_eq [QuasiCompact U.ι] :
    ∃ e : (nashModificationQuotient F 1 U hF hr).obj ⟶ 𝟙_ (nashModification F 1 U hF hr).Modules,
      Mono e ∧ nashModificationQuotientπ F 1 U hF hr ≫ e =
        (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
          (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom := by
  set ν := nashModificationToBase F 1 U hF hr
  set j := toNashModification F 1 U hF hr
  set q := nashModificationQuotientπ F 1 U hF hr
  set ψ := (pullback ν).map φ ≫ (pullbackObjUnitIso ν).hom
  -- Over `U`, the universal quotient is the identity quotient and `ψ` is `φ|_U`.
  have : IsIso ((pullback j).map q) := by
    have h := (nashModificationQuotientRestrictIso F 1 U hF hr).isIso_hom
    rw [nashModificationQuotientRestrictIso_hom] at h
    have := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h
    exact IsIso.of_isIso_comp_left ((pullbackComp j ν).inv.app F) _
  have : Mono ((pullback j).map ψ) := by
    -- As `j ≫ ν` is the inclusion of `U`, the pullback of `ψ` along `j` is `φ|_U` up to the
    -- comparison isomorphisms of pullbacks.
    have key : ∀ {f : U.toScheme ⟶ X} (h : j ≫ ν = f),
        (pullback j).map ψ ≫ (pullbackObjUnitIso j).hom =
          (pullbackComp j ν ≪≫ pullbackCongr h).hom.app F ≫ (pullback f).map φ ≫
            (pullbackObjUnitIso f).hom := by
      rintro _ rfl
      rw [Functor.map_comp, Category.assoc, ← pullbackObjUnitIso_comp, pullbackCongr_refl,
        Iso.trans_refl, ← NatTrans.naturality_assoc, Functor.comp_map, Iso.hom_inv_id_app_assoc]
    have : Mono ((pullback j).map ψ ≫ (pullbackObjUnitIso j).hom) := by
      rw [key (toNashModification_nashModificationToBase F 1 U hF hr)]
      infer_instance
    exact mono_of_mono _ (pullbackObjUnitIso j).hom
  -- Morphisms into finite locally free sheaves on `N` vanish if they vanish over `U`.
  have hj {M N' : (nashModification F 1 U hF hr).Modules} (hN : isFiniteLocallyFree _ N')
      {a : M ⟶ N'} (ha : (pullback j).map a = 0) : a = 0 :=
    hom_ext_of_pullback_map_eq j hN (ha.trans (Functor.map_zero _ _ _).symm)
  have hk : kernel.ι q ≫ ψ = 0 := by
    refine hj (ObjectProperty.prop_unit (isFiniteLocallyFree _)) ?_
    rw [Functor.map_comp, (cancel_mono ((pullback j).map q)).mp (by
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp] :
        (pullback j).map (kernel.ι q) ≫ (pullback j).map q = 0 ≫ (pullback j).map q), zero_comp]
  refine ⟨Abelian.epiDesc q ψ hk, Abelian.mono_of_kernel_ι_eq_zero _ ?_,
    Abelian.comp_epiDesc q ψ hk⟩
  have : Mono ((pullback j).map (Abelian.epiDesc q ψ hk)) := by
    rw [← IsIso.inv_hom_id_assoc ((pullback j).map q) ((pullback j).map (Abelian.epiDesc q ψ hk)),
      ← Functor.map_comp, Abelian.comp_epiDesc]
    infer_instance
  refine hj (nashModificationQuotient F 1 U hF hr).property ?_
  rw [← cancel_mono ((pullback j).map (Abelian.epiDesc q ψ hk)), ← Functor.map_comp,
    kernel.condition, Functor.map_zero, zero_comp]

/-- A factorization of the pullback of `φ` through the universal quotient has the image ideal
`I·𝒪_N`. -/
private theorem imageIdealSheaf_eq_comap_nashModificationToBase
    (e : (nashModificationQuotient F 1 U hF hr).obj ⟶ 𝟙_ (nashModification F 1 U hF hr).Modules)
    (he : nashModificationQuotientπ F 1 U hF hr ≫ e =
      (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom) :
    e.imageIdealSheaf = φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr) := by
  rw [← Hom.imageIdealSheaf_pullback, ← he, Hom.imageIdealSheaf_comp_of_epi]

include hφ in
/-- **The ideal `I·𝒪_N` is invertible.** On the Nash modification `N(X, F, 1, U)`, the inverse
image of the image ideal sheaf of `φ` is an effective Cartier ideal: it is the image of an
injection of the universal invertible quotient into the structure sheaf. -/
theorem isEffectiveCartier_comap_nashModificationToBase [QuasiCompact U.ι] :
    (φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr)).IsEffectiveCartier := by
  obtain ⟨e, he, hqe⟩ := exists_mono_nashModificationQuotientπ_comp_eq F U hF hr φ hφ
  rw [← imageIdealSheaf_eq_comap_nashModificationToBase F U hF hr φ e hqe]
  exact InvertibleSheaf.isEffectiveCartier_imageIdealSheaf ⟨_,
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr
      (rank_nashModificationQuotient F 1 U hF hr)⟩ e

/-- **The Nash modification of a rank-one sheaf is a blowup.** Let `F` be invertible over an open
`U` whose inclusion is quasi-compact and scheme-theoretically dense, and let `φ : F ⟶ 𝒪_X` be
injective over `U`. Then the Nash modification `N(X, F, 1, U)` is isomorphic over `X` to the blowup
of `X` along the image ideal sheaf of `φ`. The isomorphism and its inverse are the lifts given by
the universal properties of the blowup and of the Nash modification. -/
def nashModificationBlowupIso [QuasiCompact U.ι] [IsSchemeTheoreticallyDominant U.ι] :
    nashModification F 1 U hF hr ≅ φ.imageIdealSheaf.blowup :=
  have := isSchemeTheoreticallyDominant_preimage_blowupToBase F U hF hr φ hφ
  let ν := nashModificationToBase F 1 U hF hr
  let π := φ.imageIdealSheaf.blowupToBase
  let a := nashModificationLift F 1 U hF hr π (blowupQuotientπ F φ) (rank_blowupQuotient F φ)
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
  have h := exists_mono_nashModificationQuotientπ_comp_eq F U hF hr φ hφ
  have := h.choose_spec.1
  h.choose.imageIdealSheafIso ≪≫ eqToIso (congrArg IdealSheafData.sheaf
    (imageIdealSheaf_eq_comap_nashModificationToBase F U hF hr φ _ h.choose_spec.2))

/-- The isomorphism of the universal quotient with `I·𝒪_N`, followed by the inclusion of `I·𝒪_N`
into the structure sheaf, carries the universal quotient map to the pullback of `φ`. -/
@[reassoc]
theorem nashModificationQuotientπ_nashModificationQuotientIsoComap_hom_sheafι [QuasiCompact U.ι] :
    nashModificationQuotientπ F 1 U hF hr ≫ (nashModificationQuotientIsoComap F U hF hr φ hφ).hom ≫
        (φ.imageIdealSheaf.comap (nashModificationToBase F 1 U hF hr)).sheafι =
      (pullback (nashModificationToBase F 1 U hF hr)).map φ ≫
        (pullbackObjUnitIso (nashModificationToBase F 1 U hF hr)).hom := by
  have h := exists_mono_nashModificationQuotientπ_comp_eq F U hF hr φ hφ
  have := h.choose_spec.1
  have hι : ∀ (I J : (nashModification F 1 U hF hr).IdealSheafData) (h : I = J),
      eqToHom (congrArg IdealSheafData.sheaf h) ≫ J.sheafι = I.sheafι := by
    rintro I _ rfl
    exact Category.id_comp _
  refine Eq.trans ?_ h.choose_spec.2
  simp only [nashModificationQuotientIsoComap, Iso.trans_hom, eqToIso.hom]
  -- The unit is presented both in `Scheme.Modules` and in `SheafOfModules`, so `rw` cannot
  -- reassociate these composites; the steps are applied as terms.
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hι _ _ (imageIdealSheaf_eq_comap_nashModificationToBase F U hF hr φ _
      h.choose_spec.2))).trans (Hom.imageIdealSheafIso_hom_ι _)))

end

end AlgebraicGeometry.Scheme.Modules
