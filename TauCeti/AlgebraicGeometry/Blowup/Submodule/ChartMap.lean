/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Submodule.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward

/-!
# Pullback of affine charts of a submodule blowup

For a subset `F` generating the unit ideal in the ambient ring `B`, the evaluation map
`Spec B ⟶ Proj R(J)` pulls back the blowup chart indexed by a nonempty finite subset `S ⊆ F`
to the principal open of the product `t` of the elements of `S`. In affine coordinates the map
on this open is induced by the inclusion `C[F/S] → B[1/t]`. The pullback square identifies the
affine restriction of a pushed-forward module sheaf with the localized module over this chart
ring.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, (1.2)(ii) and the proof of (1.3).
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme.Modules
open Finset

namespace TauCeti.AlgebraicGeometry.submoduleBlowup

universe u

variable (C : Type u) {B : Type u} [CommRing C] [CommRing B] [Algebra C B]
  {F : Set B} {S : Finset B}

section Pullback

variable (L : Type u) [CommRing L] [Algebra C L] [Algebra B L]
  [IsScalarTower C B L] [IsLocalization.Away (∏ g ∈ S, g) L]

/-- The inverse image of a product chart of the blowup is the spectrum of the localization
of the ambient ring, with its map to the chart induced by the fraction subalgebra inclusion. -/
theorem isPullback_fromSpec_basicOpenIsoSpec (hF : Ideal.span F = ⊤)
    (hS : (S : Set B) ⊆ F) (hS₀ : S.Nonempty) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap B L)))
      (Spec.map (CommRingCat.ofHom (fractionSubalgebra C F S L).val.toRingHom))
      (fromSpec C hF) ((basicOpenIsoSpec C L hS hS₀).inv ≫
        (Proj.basicOpen (gradedRing C F) (monomialProd C hS)).ι) := by
  let t := ∏ g ∈ S, g
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B L))) :=
    IsOpenImmersion.of_isLocalization t
  refine (IsOpenImmersion.isPullback _ _ _ _ (specMap_comp_fromSpec C L hF hS hS₀) ?_).flip
  -- The open immersion of the localized spectrum has image the principal open of `t`.
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι,
    fromSpec_preimage_monomialProd C hF hS]
  ext : 1
  exact (PrimeSpectrum.localization_away_comap_range L t).symm

end Pullback

/-- The affine restriction of the direct image of `M~` to the product chart is the sheaf
associated with the localization `M[1/t]`, viewed as a module over the fraction
subalgebra of `B[1/t]`. -/
noncomputable def pullbackPushforwardTildeIso (hF : Ideal.span F = ⊤)
    (hS : (S : Set B) ⊆ F) (hS₀ : S.Nonempty) (M : ModuleCat.{u} B) :
    let t := ∏ g ∈ S, g
    let L := Localization.Away t
    let D := fractionSubalgebra C F S L
    ((pullback ((basicOpenIsoSpec C L hS hS₀).inv ≫
      (Proj.basicOpen (gradedRing C F) (monomialProd C hS)).ι)).obj
        ((pushforward (fromSpec C hF)).obj (tilde M))) ≅
      tilde ((ModuleCat.restrictScalars D.val).obj
        (ModuleCat.of L (LocalizedModule (.powers t) M))) := by
  let t := ∏ g ∈ S, g
  let L := Localization.Away t
  let i := CommRingCat.ofHom (algebraMap B L)
  let j := CommRingCat.ofHom (fractionSubalgebra C F S L).val.toRingHom
  let H := isPullback_fromSpec_basicOpenIsoSpec C L hF hS hS₀
  letI := isIso_pushforwardBaseChange_app_of_isAffineHom H (tilde M)
  exact asIso ((pushforwardBaseChange H.toCommSq).app (tilde M)) ≪≫
    (pushforward (Spec.map j)).mapIso
      ((tildeFunctorCompPullbackIso i).app M ≪≫
        (tilde.functor (.of L)).mapIso (M.extendScalarsLocalizationIso (.powers t))) ≪≫
    (tildeRestrictScalarsIsoPushforward j _).symm

/-- In the module comparison on an affine chart, the global section coming from `m`
restricts to the section of the localized element `m/1`. -/
theorem pullbackPushforwardTildeIso_hom_app_toOpen (hF : Ideal.span F = ⊤)
    (hS : (S : Set B) ⊆ F) (hS₀ : S.Nonempty) (M : ModuleCat.{u} B) (m : M) :
    let t := ∏ g ∈ S, g
    let L := Localization.Away t
    let D := fractionSubalgebra C F S L
    let k := (basicOpenIsoSpec C L hS hS₀).inv ≫
      (Proj.basicOpen (gradedRing C F) (monomialProd C hS)).ι
    (pullbackPushforwardTildeIso C hF hS hS₀ M).hom.app ⊤
        (k.pullbackSectionsLE ((pushforward (fromSpec C hF)).obj (tilde M))
          ⊤ ⊤ k.preimage_top.ge (tildeToTop (R := .of B) M m)) =
      tildeToTop (R := .of D) ((ModuleCat.restrictScalars D.val).obj
        (ModuleCat.of L (LocalizedModule (.powers t) M))) (LocalizedModule.mk m 1) := by
  let t := ∏ g ∈ S, g
  let L := Localization.Away t
  let D := fractionSubalgebra C F S L
  let i := CommRingCat.ofHom (algebraMap B L)
  let j := CommRingCat.ofHom D.val.toRingHom
  let k := (basicOpenIsoSpec C L hS hS₀).inv ≫
    (Proj.basicOpen (gradedRing C F) (monomialProd C hS)).ι
  let H := isPullback_fromSpec_basicOpenIsoSpec C L hF hS hS₀
  let N := ModuleCat.of L (LocalizedModule (.powers t) M)
  let e : (pullback (Spec.map i)).obj (tilde M) ≅ tilde (R := .of L) N :=
    (tildeFunctorCompPullbackIso i).app M ≪≫
      (tilde.functor (.of L)).mapIso (M.extendScalarsLocalizationIso (.powers t))
  let e' := tildeRestrictScalarsIsoPushforward j N
  let b := (pushforwardBaseChange H.toCommSq).app (tilde M)
  let s := tildeToTop (R := .of B) M m
  let v := k.pullbackSectionsLE ((pushforward (fromSpec C hF)).obj (tilde M))
    ⊤ ⊤ k.preimage_top.ge s
  let w := (Spec.map i).pullbackSectionsLE (tilde M) ⊤ ⊤ le_top s
  let z := LocalizedModule.mk m (1 : Submonoid.powers t)
  have hb : b.app ⊤ v = w :=
    pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq (tilde M) ⊤ ⊤
      k.preimage_top.ge s
  have he : e.hom.app ⊤ w = tildeToTop (R := .of L) N z := by
    have h :=
      moduleSpecΓFunctor_map_comp_tilde_map i (M.extendScalarsLocalizationIso (.powers t)).hom m
    have hloc := M.extendScalarsLocalizationIso_hom_one_tmul (.powers t) m
    dsimp only [w]
    rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply]
    exact h.trans (congrArg (tildeToTop (R := .of L) N) hloc)
  have he' : e'.hom.app ⊤ (tildeToTop (R := .of D) _ z) = tildeToTop (R := .of L) N z :=
    tildeRestrictScalarsIsoPushforward_hom_toOpen j N z
  calc
    _ = e'.inv.app ⊤ (e.hom.app ⊤ (b.app ⊤ v)) := by
      -- Pushforward evaluates a morphism at the inverse image of the open, which is
      -- definitionally the top open in this computation on global sections.
      rfl
    _ = e'.inv.app ⊤ (e'.hom.app ⊤ (tildeToTop (R := .of D) _ z)) :=
      congrArg (e'.inv.app ⊤) ((congrArg (e.hom.app ⊤) hb).trans (he.trans he'.symm))
    _ = _ := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app,
        ConcreteCategory.id_apply]
      rfl

end TauCeti.AlgebraicGeometry.submoduleBlowup
