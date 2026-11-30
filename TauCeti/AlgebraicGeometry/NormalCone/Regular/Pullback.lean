/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle

/-!
# The normal cone of a base change inside the pulled-back normal bundle

Let `i : X ⟶ Y` be a closed regular immersion of codimension `d`, with conormal sheaf `I/I²`, let
`f : Y' ⟶ Y` be any morphism, and let `i' : X' ⟶ Y'` be the base change of `i` along `f`, with
projection `g : X' ⟶ X`. The normal cone of `i` is the normal bundle `N = 𝕍((I/I²)^∨)`
(`IsRegularImmersion.normalConeOverIsoTotalSpaceScheme`), and the normal cone of `i'` embeds in
the base change of the normal cone of `i` (`Scheme.Hom.normalConeToPullback`). Since the total
space of a vector bundle commutes with base change (`totalSpaceSchemeBaseChangeIso`), this gives
the closed immersion

`C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨) = g^* N`

over `X'`: the normal cone of the base change is a closed cone in the pulled-back normal bundle
(Fulton, *Intersection Theory*, §6.1). This is the embedding along which the refined Gysin map
of `i` specialises a class on `Y'`; no hypothesis on `f` is needed.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.normalConeToPullbackNormalBundle hi h`: for a
  closed regular immersion `i` and a pullback square `h`, the morphism
  `C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨)`, a closed immersion
  (`isClosedImmersion_normalConeToPullbackNormalBundle`) over `X'`
  (`normalConeToPullbackNormalBundle_hom`).

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §6.1.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

open TauCeti.AlgebraicGeometry

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsClosedImmersion i] [IsClosedImmersion i'] {d : ℕ}

/-- For a closed regular immersion `i`, the base change `X' ×_X C_X Y` of its normal cone along
`g : X' ⟶ X` is the total space of the pulled-back dual conormal sheaf `g^* (I/I²)^∨`, as affine
schemes over `X'`: the base change of `normalConeOverIsoTotalSpaceScheme`, followed by the
compatibility of total spaces with base change. -/
def pullbackNormalConeOverIsoTotalSpaceScheme (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (baseChangeAffineSchemeOver g).obj i.normalConeOver ≅
      (totalSpaceScheme X').obj
        ((FiniteLocallyFreeSheaf.pullback g).obj (FiniteLocallyFreeSheaf.dual hi.conormal.obj)) :=
  (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
    ((totalSpaceSchemeBaseChangeIso g).app (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).symm

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is the
base change of `normalConeOverIsoTotalSpaceScheme`, followed by the inverse of
`totalSpaceSchemeBaseChangeIso`. -/
theorem pullbackNormalConeOverIsoTotalSpaceScheme_def (hi : i.IsRegularImmersion d)
    (g : X' ⟶ X) :
    hi.pullbackNormalConeOverIsoTotalSpaceScheme g =
      (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
        ((totalSpaceSchemeBaseChangeIso g).app
          (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).symm :=
  (rfl)

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is
compatible with the projections to `C_X Y` and to `𝕍((I/I²)^∨)`: followed by the projection
`totalSpacePullbackFst`, it is the first projection of `X' ×_X C_X Y` followed by
`normalConeOverIsoTotalSpaceScheme`. -/
@[reassoc]
theorem pullbackNormalConeOverIsoTotalSpaceScheme_hom_left_totalSpacePullbackFst
    (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫
        (totalSpacePullbackFst g (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left =
      pullback.fst i.normalConeOver.hom g ≫ hi.normalConeOverIsoTotalSpaceScheme.hom.left := by
  rw [pullbackNormalConeOverIsoTotalSpaceScheme_def, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom]
  have hE : ((totalSpaceSchemeBaseChangeIso g).inv.app
        (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left ≫
      ((totalSpaceSchemeBaseChangeIso g).hom.app
        (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left = 𝟙 _ :=
    ((MorphismProperty.Comma.forget _ _ _ _ _ ⋙ Comma.fst _ _).mapIso
      ((totalSpaceSchemeBaseChangeIso g).app _)).inv_hom_id
  have hF : ((totalSpaceSchemeBaseChangeIso g).inv.app
        (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left ≫
      (totalSpacePullbackFst g (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left =
        pullback.fst _ g :=
    (congrArg _ (totalSpaceSchemeBaseChangeIso_hom_app_left_fst g _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hE).trans (Category.id_comp _)))
  exact (Category.assoc _ _ _).trans
    ((congrArg _ hF).trans (baseChangeAffineSchemeOver_map_left_fst g _))

/-- **The normal cone of a base change lies in the pulled-back normal bundle.** For a closed
regular immersion `i : X ⟶ Y` and a pullback square `h` exhibiting the closed immersion
`i' : X' ⟶ Y'` as the base change of `i` along `f : Y' ⟶ Y`, with projection `g : X' ⟶ X`, the
morphism `C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨)` from the normal cone of `i'` to the pullback of the normal
bundle of `i`: the closed immersion `C_{X'} Y' ⟶ X' ×_X C_X Y` (`normalConeToPullback`) followed
by `pullbackNormalConeOverIsoTotalSpaceScheme`. It is a closed immersion
(`isClosedImmersion_normalConeToPullbackNormalBundle`) over `X'`
(`normalConeToPullbackNormalBundle_hom`). -/
def normalConeToPullbackNormalBundle (hi : i.IsRegularImmersion d) (h : IsPullback i' g f i) :
    i'.normalCone ⟶ ((totalSpaceScheme X').obj ((FiniteLocallyFreeSheaf.pullback g).obj
      (FiniteLocallyFreeSheaf.dual hi.conormal.obj))).left :=
  normalConeToPullback h ≫ (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle is
`normalConeToPullback` followed by `pullbackNormalConeOverIsoTotalSpaceScheme`. -/
theorem normalConeToPullbackNormalBundle_def (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h =
      normalConeToPullback h ≫ (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
  (rfl)

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle lies
over `X'`. -/
@[reassoc (attr := simp)]
theorem normalConeToPullbackNormalBundle_hom (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h ≫ ((totalSpaceScheme X').obj
        ((FiniteLocallyFreeSheaf.pullback g).obj
          (FiniteLocallyFreeSheaf.dual hi.conormal.obj))).hom =
      i'.normalConeToBase := by
  have hw : (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫ ((totalSpaceScheme X').obj
      ((FiniteLocallyFreeSheaf.pullback g).obj
        (FiniteLocallyFreeSheaf.dual hi.conormal.obj))).hom = pullback.snd _ _ :=
    MorphismProperty.Over.w _
  rw [normalConeToPullbackNormalBundle_def]
  -- `rw [Category.assoc]` fails here: `@IsAffineHom` only has type `MorphismProperty Scheme`
  -- after unfolding, so the goal is not type-correct at implicit transparency.
  exact (Category.assoc _ _ _).trans ((congrArg _ hw).trans (normalConeToPullback_snd h))

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle,
followed by the projection `totalSpacePullbackFst` to `𝕍((I/I²)^∨)`, is `normalConeToPullback`
followed by the projection to `C_X Y` and by `normalConeOverIsoTotalSpaceScheme`. -/
@[reassoc]
theorem normalConeToPullbackNormalBundle_totalSpacePullbackFst (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h ≫
        (totalSpacePullbackFst g (FiniteLocallyFreeSheaf.dual hi.conormal.obj)).left =
      normalConeToPullback h ≫ pullback.fst i.normalConeOver.hom g ≫
        hi.normalConeOverIsoTotalSpaceScheme.hom.left := by
  rw [normalConeToPullbackNormalBundle_def]
  -- Associativity as a term, as in `normalConeToPullbackNormalBundle_hom`.
  exact (Category.assoc _ _ _).trans
    (congrArg _ (hi.pullbackNormalConeOverIsoTotalSpaceScheme_hom_left_totalSpacePullbackFst g))

/-- **The normal cone of a base change is a closed cone in the pulled-back normal bundle**
(Fulton, *Intersection Theory*, §6.1): for a closed regular immersion `i` and a pullback square of
closed immersions, `C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨)` is a closed immersion. -/
instance isClosedImmersion_normalConeToPullbackNormalBundle (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    IsClosedImmersion (hi.normalConeToPullbackNormalBundle h) := by
  rw [normalConeToPullbackNormalBundle_def]
  have : IsIso (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
    Functor.map_isIso (MorphismProperty.Comma.forget _ _ _ _ _ ⋙ Comma.fst _ _)
      (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom
  -- Instance search fails on the unfolded composite, so both factors are named.
  have hI : IsClosedImmersion (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance hI

end

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
