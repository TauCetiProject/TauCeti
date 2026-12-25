/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Normal cones and normal bundles of regular immersions under base change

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

If the base change `i'` is again regular of codimension `d`, then the conormal sheaf and the normal
bundle themselves commute with base change, for immersions that need not be closed:
`g^* (I/I²) ≅ I'/I'²` and `g^* N_{X/Y} ≅ N_{X'/Y'}`. The comparison of conormal sheaves is always an
epimorphism, and an epimorphism of vector bundles of the same rank is an isomorphism; so `f` need
not be flat.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.normalConeToPullbackNormalBundle hi h`: for a
  closed regular immersion `i` and a pullback square `h`, the morphism
  `C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨)`, a closed immersion
  (`isClosedImmersion_normalConeToPullbackNormalBundle`) over `X'`
  (`normalConeToPullbackNormalBundle_hom`).
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.isIso_conormalPullbackHom hi hi' h`: the
  comparison of conormal sheaves is an isomorphism when both immersions are regular of the same
  codimension, with the isomorphisms `pullbackConormalIso` of conormal bundles,
  `pullbackDeterminantConormalIso` of their determinants and `pullbackNormalBundleIso` of normal
  bundles.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §6.1.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

open TauCeti.AlgebraicGeometry

noncomputable section

section NormalCone

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsClosedImmersion i] [IsClosedImmersion i'] {d : ℕ}

/-- For a closed regular immersion `i`, the base change `X' ×_X C_X Y` of its normal cone along
`g : X' ⟶ X` is the total space of the pulled-back dual conormal sheaf `g^* (I/I²)^∨`, as affine
schemes over `X'`: the base change of `normalConeOverIsoTotalSpaceScheme`, followed by the
compatibility of total spaces with base change. -/
def pullbackNormalConeOverIsoTotalSpaceScheme (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (baseChangeAffineSchemeOver g).obj i.normalConeOver ≅
      (totalSpaceScheme X').obj ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj) :=
  (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
    ((totalSpaceSchemeBaseChangeIso g).app hi.normalBundle.obj).symm

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is the
base change of `normalConeOverIsoTotalSpaceScheme`, followed by the inverse of
`totalSpaceSchemeBaseChangeIso`. -/
theorem pullbackNormalConeOverIsoTotalSpaceScheme_def (hi : i.IsRegularImmersion d)
    (g : X' ⟶ X) :
    hi.pullbackNormalConeOverIsoTotalSpaceScheme g =
      (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
        ((totalSpaceSchemeBaseChangeIso g).app hi.normalBundle.obj).symm :=
  (rfl)

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is
compatible with the projections to `C_X Y` and to `𝕍((I/I²)^∨)`: followed by the projection
`totalSpacePullbackFst`, it is the first projection of `X' ×_X C_X Y` followed by
`normalConeOverIsoTotalSpaceScheme`. -/
@[reassoc]
theorem pullbackNormalConeOverIsoTotalSpaceScheme_hom_left_totalSpacePullbackFst
    (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫
        (totalSpacePullbackFst g hi.normalBundle.obj).left =
      pullback.fst i.normalConeOver.hom g ≫ hi.normalConeOverIsoTotalSpaceScheme.hom.left := by
  rw [pullbackNormalConeOverIsoTotalSpaceScheme_def, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom]
  -- `rw [Category.assoc]` fails here: `@IsAffineHom` only has type `MorphismProperty Scheme`
  -- after unfolding, so the goal is not type-correct at implicit transparency.
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (totalSpaceSchemeBaseChangeIso_inv_app_left_totalSpacePullbackFst g _)).trans
      (baseChangeAffineSchemeOver_map_left_fst g _))

/-- **The normal cone of a base change lies in the pulled-back normal bundle.** For a closed
regular immersion `i : X ⟶ Y` and a pullback square `h` exhibiting the closed immersion
`i' : X' ⟶ Y'` as the base change of `i` along `f : Y' ⟶ Y`, with projection `g : X' ⟶ X`, the
morphism `C_{X'} Y' ⟶ 𝕍(g^* (I/I²)^∨)` from the normal cone of `i'` to the pullback of the normal
bundle of `i`: the closed immersion `C_{X'} Y' ⟶ X' ×_X C_X Y` (`normalConeToPullback`) followed
by `pullbackNormalConeOverIsoTotalSpaceScheme`. It is a closed immersion
(`isClosedImmersion_normalConeToPullbackNormalBundle`) over `X'`
(`normalConeToPullbackNormalBundle_hom`). -/
def normalConeToPullbackNormalBundle (hi : i.IsRegularImmersion d) (h : IsPullback i' g f i) :
    i'.normalCone ⟶ ((totalSpaceScheme X').obj
      ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).left :=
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
        ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).hom =
      i'.normalConeToBase := by
  have hw : (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫ ((totalSpaceScheme X').obj
      ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).hom = pullback.snd _ _ :=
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
        (totalSpacePullbackFst g hi.normalBundle.obj).left =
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
  -- Instance search fails on the unfolded composite, so both factors are named.
  have hI : IsClosedImmersion (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance hI

end NormalCone

/-! ### The conormal sheaf and the normal bundle -/

section Conormal

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i] [IsImmersion i'] {d : ℕ}

/-- **The conormal sheaf of a regular immersion commutes with base change** along any morphism for
which the base change is again a regular immersion of the same codimension. The comparison
`g^* (I/I²) ⟶ I'/I'²` is always an epimorphism, and here its source and target are locally free of
the same rank. No flatness is assumed. -/
theorem isIso_conormalPullbackHom (hi : i.IsRegularImmersion d) (hi' : i'.IsRegularImmersion d)
    (h : IsPullback i' g f i) : IsIso (i.conormalPullbackHom h) := by
  refine Scheme.Modules.Hom.isIso_of_epi_of_rank_le
    (E := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback g hi.isFiniteLocallyFree_conormal⟩)
    (F := ⟨_, hi'.isFiniteLocallyFree_conormal⟩) (i.conormalPullbackHom h) fun x ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply g ⟨_, hi.isFiniteLocallyFree_conormal⟩,
    FiniteLocallyFreeSheaf.rank_eq_of_iso (F := hi.conormal.obj) (eqToIso hi.conormal_obj_obj.symm),
    FiniteLocallyFreeSheaf.rank_eq_of_iso (F := hi'.conormal.obj)
      (eqToIso hi'.conormal_obj_obj.symm),
    FiniteLocallyFreeSheaf.FixedRank.rank_apply, FiniteLocallyFreeSheaf.FixedRank.rank_apply]

/-- **Base change of the conormal bundle of a regular immersion.** For a cartesian square whose
two immersions are regular of codimension `d`, the comparison `g^* (I/I²) ≅ I'/I'²` as an
isomorphism of vector bundles of rank `d`. -/
def pullbackConormalIso (hi : i.IsRegularImmersion d) (hi' : i'.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    (FiniteLocallyFreeSheaf.FixedRank.pullback g).obj hi.conormal ≅ hi'.conormal :=
  have := hi.isIso_conormalPullbackHom hi' h
  ObjectProperty.isoMk _ <| ObjectProperty.isoMk _ <|
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj, hi.conormal_obj_obj]) ≪≫
      asIso (i.conormalPullbackHom h) ≪≫ eqToIso hi'.conormal_obj_obj.symm

/-- On underlying sheaves, `pullbackConormalIso` is the comparison `conormalPullbackHom` of
conormal sheaves. -/
@[simp]
theorem pullbackConormalIso_hom_hom_hom (hi : i.IsRegularImmersion d)
    (hi' : i'.IsRegularImmersion d) (h : IsPullback i' g f i) :
    (hi.pullbackConormalIso hi' h).hom.hom.hom =
      eqToHom (by
        rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
          FiniteLocallyFreeSheaf.pullback_obj_obj, hi.conormal_obj_obj]) ≫
        i.conormalPullbackHom h ≫ eqToHom hi'.conormal_obj_obj.symm :=
  (rfl)

/-- For a cartesian square whose two immersions are regular of codimension `d`, the isomorphism
`g^* det (I/I²) ≅ det (I'/I'²)` given by the determinant of `pullbackConormalIso`. -/
def pullbackDeterminantConormalIso (hi : i.IsRegularImmersion d) (hi' : i'.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    (InvertibleSheaf.pullback g).obj ((FiniteLocallyFreeSheaf.determinant X d).obj hi.conormal) ≅
      (FiniteLocallyFreeSheaf.determinant X' d).obj hi'.conormal :=
  (FiniteLocallyFreeSheaf.pullbackDeterminantIso g d).app hi.conormal ≪≫
    (FiniteLocallyFreeSheaf.determinant X' d).mapIso (hi.pullbackConormalIso hi' h)

/-- `pullbackDeterminantConormalIso` is the compatibility of the determinant with pullback,
followed by the determinant of `pullbackConormalIso`. -/
theorem pullbackDeterminantConormalIso_def (hi : i.IsRegularImmersion d)
    (hi' : i'.IsRegularImmersion d) (h : IsPullback i' g f i) :
    hi.pullbackDeterminantConormalIso hi' h =
      (FiniteLocallyFreeSheaf.pullbackDeterminantIso g d).app hi.conormal ≪≫
        (FiniteLocallyFreeSheaf.determinant X' d).mapIso (hi.pullbackConormalIso hi' h) :=
  (rfl)

/-- **Base change of the normal bundle of a regular immersion.** For a cartesian square whose two
immersions are regular of codimension `d`, the isomorphism `g^* N_{X/Y} ≅ N_{X'/Y'}`, dual to the
isomorphism `pullbackConormalIso` of conormal bundles. -/
def pullbackNormalBundleIso (hi : i.IsRegularImmersion d) (hi' : i'.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    (FiniteLocallyFreeSheaf.FixedRank.pullback g).obj hi.normalBundle ≅ hi'.normalBundle :=
  ObjectProperty.isoMk _ <|
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, hi.normalBundle_obj]) ≪≫
    FiniteLocallyFreeSheaf.pullbackDualIso g hi.conormal.obj ≪≫
    FiniteLocallyFreeSheaf.dualIsoOfIso
      ((eqToIso (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj g hi.conormal)).symm ≪≫
        (FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X' d).mapIso
          (hi.pullbackConormalIso hi' h)).symm ≪≫
    eqToIso hi'.normalBundle_obj.symm

/-- `pullbackNormalBundleIso` is the compatibility of duals with pullback, followed by the dual of
the inverse of `pullbackConormalIso`. -/
@[simp]
theorem pullbackNormalBundleIso_hom_hom (hi : i.IsRegularImmersion d)
    (hi' : i'.IsRegularImmersion d) (h : IsPullback i' g f i) :
    (hi.pullbackNormalBundleIso hi' h).hom.hom =
      eqToHom (by
        rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj, hi.normalBundle_obj]) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso g hi.conormal.obj).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((hi.pullbackConormalIso hi' h).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj g hi.conormal)).op ≫
      eqToHom hi'.normalBundle_obj.symm := by
  simp only [pullbackNormalBundleIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, FiniteLocallyFreeSheaf.dualIsoOfIso_hom, eqToIso.hom]
  rfl

end Conormal

end

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
