/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.CategoryTheory.Comma.Over

/-!
# Scheme-theoretic images over a common base

A morphism of schemes over `S` factors over `S` through its scheme-theoretic image, with
structure map given by the closed immersion into the original target followed by the target's
structure map. This factorization is used to construct images of group scheme homomorphisms.
For a quasi-compact morphism, `imageOverPullbackIso` identifies the image after flat base change
and is compatible with both maps in the factorization. This comparison is used to transfer
geometric integrality to scheme-theoretic images.
-/

public section

open AlgebraicGeometry CategoryTheory.Limits

namespace CategoryTheory.Over.Hom

universe u

variable {S : Scheme.{u}} {G H : Over S}

/-- The scheme-theoretic image of a morphism over `S`, equipped with its structure morphism
through the target. -/
-- The dependent types of the two maps identify its underlying scheme with the schematic image.
noncomputable abbrev imageOver (f : G ⟶ H) : Over S :=
  Over.mk (f.left.imageι ≫ H.hom)

@[simp]
lemma imageOver_left (f : G ⟶ H) : f.imageOver.left = f.left.image :=
  (rfl)

@[simp]
lemma imageOver_hom (f : G ⟶ H) : f.imageOver.hom = f.left.imageι ≫ H.hom :=
  (rfl)

/-- The closed immersion of a scheme-theoretic image into the target over the common base. -/
noncomputable def imageιOver (f : G ⟶ H) : f.imageOver ⟶ H :=
  Over.homMk f.left.imageι

@[simp]
lemma imageιOver_left (f : G ⟶ H) : f.imageιOver.left = f.left.imageι :=
  (rfl)

/-- The canonical factor to the scheme-theoretic image, as a morphism over the common base. -/
noncomputable def toImageOver (f : G ⟶ H) : G ⟶ f.imageOver :=
  Over.homMk f.left.toImage (f.left.toImage_imageι_assoc H.hom |>.trans (Over.w f))

@[simp]
lemma toImageOver_left (f : G ⟶ H) : f.toImageOver.left = f.left.toImage :=
  (rfl)

/-- The canonical map to the image followed by its inclusion recovers the morphism over `S`. -/
@[reassoc (attr := simp)]
lemma toImageOver_imageιOver (f : G ⟶ H) : f.toImageOver ≫ f.imageιOver = f := by
  ext
  simp

/-- Transporting a morphism along equalities of its source and target transports its
scheme-theoretic image and the inclusion into the target. -/
def imageOverCongr {G' H' : Over S} {f : G ⟶ H} {g : G' ⟶ H'}
    (hG : G = G') (hH : H = H') (h : f = eqToHom hG ≫ g ≫ eqToHom hH.symm) :
    Σ' hI : f.imageOver = g.imageOver,
      f.imageιOver ≫ eqToHom hH = eqToHom hI ≫ g.imageιOver := by
  subst G'
  subst H'
  have hfg : f = g := by simpa using h
  subst g
  exact ⟨rfl, by simp⟩

/-- The image inclusion over the base is a closed immersion of underlying schemes. -/
instance isClosedImmersion_imageιOver (f : G ⟶ H) : IsClosedImmersion f.imageιOver.left := by
  rw [imageιOver_left]
  infer_instance

/-- The map to the image of a quasi-compact morphism is quasi-compact. -/
instance quasiCompact_toImageOver (f : G ⟶ H) [QuasiCompact f.left] :
    QuasiCompact f.toImageOver.left := by
  rw [toImageOver_left]
  infer_instance

/-- The map to the image of a quasi-compact morphism is schematically dominant. -/
instance isSchemeTheoreticallyDominant_toImageOver (f : G ⟶ H) [QuasiCompact f.left] :
    IsSchemeTheoreticallyDominant f.toImageOver.left := by
  rw [toImageOver_left]
  infer_instance

section FlatBaseChange

variable {T : Scheme.{u}} (f : G ⟶ H) [QuasiCompact f.left] (b : T ⟶ S) [Flat b]

private noncomputable def imageOverPullbackIsoScheme :
    Σ' e : ((Over.pullback b).map f).imageOver.left ≅ ((Over.pullback b).obj f.imageOver).left,
      e.hom ≫ ((Over.pullback b).map f.imageιOver).left =
        ((Over.pullback b).map f).imageιOver.left := by
  let g := pullback.fst H.hom b
  have h := (Over.isPullback_pullback_map_left b f).flip
  have he : ((Over.pullback b).map f).left.ker = (pullback.snd f.left g).ker := by
    rw [← h.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]
  have hi : IsPullback (pullback.fst f.imageOver.hom b) ((Over.pullback b).map f.imageιOver).left
      f.left.imageι g := by
    simpa only [g, imageιOver_left] using (Over.isPullback_pullback_map_left b f.imageιOver).flip
  refine ⟨eqToIso (congrArg Scheme.IdealSheafData.subscheme he) ≪≫ f.left.imagePullbackIso g ≪≫
    hi.isoPullback.symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    IsPullback.isoPullback_inv_snd, Scheme.Hom.imagePullbackIso_hom_snd,
    imageιOver_left]
  have comp_eq {Y : Scheme.{u}} {I J : Y.IdealSheafData} (h : I = J) :
      (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
        I.subschemeι := by
    subst J
    simp
  exact comp_eq he

/-- A quasi-compact morphism's scheme-theoretic image commutes with flat base change over `S`. -/
noncomputable def imageOverPullbackIso :
    ((Over.pullback b).map f).imageOver ≅ (Over.pullback b).obj f.imageOver :=
  Over.isoMk (imageOverPullbackIsoScheme f b).1 <| by
    rw [← Over.w ((Over.pullback b).map f.imageιOver), ← Category.assoc,
      (imageOverPullbackIsoScheme f b).2, Over.w]

/-- The flat image comparison commutes with the inclusions into the base-changed target. -/
@[reassoc (attr := simp)]
theorem imageOverPullbackIso_hom_imageιOver :
    (f.imageOverPullbackIso b).hom ≫ (Over.pullback b).map f.imageιOver =
      ((Over.pullback b).map f).imageιOver := by
  ext1
  simpa only [Over.comp_left, imageOverPullbackIso, Over.isoMk_hom_left] using
    (imageOverPullbackIsoScheme f b).2

/-- The flat image comparison commutes with the canonical maps from the base-changed source. -/
@[reassoc (attr := simp)]
theorem toImageOver_imageOverPullbackIso_hom :
    ((Over.pullback b).map f).toImageOver ≫ (f.imageOverPullbackIso b).hom =
      (Over.pullback b).map f.toImageOver := by
  have : IsClosedImmersion ((Over.pullback b).map f.imageιOver).left :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) b f.imageιOver inferInstance
  have := Over.mono_of_mono_left ((Over.pullback b).map f.imageιOver)
  apply (cancel_mono ((Over.pullback b).map f.imageιOver)).mp
  simp [← Functor.map_comp]

end FlatBaseChange

end CategoryTheory.Over.Hom
