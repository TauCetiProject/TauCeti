/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Sites.Hypercover.Zero

/-!
# Points of the base change of a group scheme

The base change of a group scheme `G` over `X` along `s : Y ⟶ X` is the pullback functor on the
over category, lifted to group objects. This file identifies the points of the base change with
points of `G` over the same test scheme viewed over the old base, through the pullback
adjunction, and shows that this identification is multiplicative. On underlying morphisms, the
identity, product and inverse of points of the base change project to those of `G`. Base change
of group schemes preserves finite limits, and affineness, flatness, local finite presentation,
local finiteness of type, smoothness, étaleness, finiteness, properness, quasi-compactness and
quasi-separatedness over the base, and base change of a homomorphism preserves
being an open immersion. For the open-cover criteria for equality of homomorphisms and for being
a homomorphism, see `CategoryTheory.Precoverage.ZeroHypercover.grp_hom_ext` and
`CategoryTheory.Precoverage.ZeroHypercover.isMonHom_of_pullback` in
`TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom`.

## Main declarations

* `TauCeti.GroupScheme.baseChangePointMulEquiv`: the multiplicative point-group identification
  furnished by the pullback adjunction.
* `TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left`: the identification is
  postcomposition with the first pullback projection.
* `TauCeti.GroupScheme.baseChangePointMulEquivOfIso`: combining `baseChangePointMulEquiv` with an
  over-category isomorphism `Z ≅ (Over.map s).obj T` to identify `T`-points of the base change
  with `Z`-points of `G`, together with `baseChangePointMulEquivOfIso_apply_left`.
* `TauCeti.GroupScheme.baseChangeSectionMulEquiv`: the identification on sections over
  the new base, expressed as points over the base-change morphism.
* `TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst` (and its `one`/`inv` analogues): the group
  law of a base change projects to the group law of the original group scheme.
* `TauCeti.GroupScheme.baseChangePointMulEquiv_grpMk_apply_left` and
  `TauCeti.GroupScheme.pullback_one_left_fst`: the first projection of a point, and of the unit
  point, of the base change `(Over.pullback s).obj G` of a group object `G` of `Over X`.
* `TauCeti.GroupScheme.pullback_mul_left_fst`: the multiplication of the base change of a group
  object `G` of `Over X` projects to the multiplication of `G`.
* `TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_left` and
  `TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_right`: naturality of the
  identification in the test scheme and in the group scheme.
* `TauCeti.GroupScheme.pullbackMapGrp_preservesFiniteLimits`: base change of group schemes
  preserves finite limits.
* `TauCeti.GroupScheme.isAffineHom_pullback_mapGrp_obj_X_hom`,
  `TauCeti.GroupScheme.locallyOfFiniteType_pullback_mapGrp_obj_X_hom`: base change of group
  schemes preserves affineness and local finiteness of type over the base. The instances
  `flat_pullback_mapGrp_obj_X_hom`, `locallyOfFinitePresentation_pullback_mapGrp_obj_X_hom`,
  `smooth_pullback_mapGrp_obj_X_hom`, `etale_pullback_mapGrp_obj_X_hom`,
  `isFinite_pullback_mapGrp_obj_X_hom`, `isProper_pullback_mapGrp_obj_X_hom`,
  `quasiCompact_pullback_mapGrp_obj_X_hom` and `quasiSeparated_pullback_mapGrp_obj_X_hom` do the
  same for flatness, local finite presentation, smoothness, étaleness, finiteness, properness,
  quasi-compactness and quasi-separatedness.
* `TauCeti.GroupScheme.isOpenImmersion_pullback_mapGrp_map`: the base change of a homomorphism
  of group schemes that is an open immersion is an open immersion. The instances
  `quasiCompact_pullback_mapCommGrp_map`, `flat_pullback_mapCommGrp_map` and
  `surjective_pullback_mapCommGrp_map` do the same for quasi-compact, flat and surjective
  homomorphisms of commutative group schemes.
* `CategoryTheory.Grp.pow_eq_one_of_openCover`: being killed by `n` is local on the base.

The naturality lemma in the test scheme is adapted from Axel Delaval, Jie Xu, and Shitan Xu's
Jacobian library, release `baef7723da528551b7d2f93bd9a9a53303b04dbc`,
`Jacobian/AlgebraicGeometry/BaseChange/GroupPoints.lean`, declaration
`AlgebraicGeometry.baseChangeHomMulEquiv_naturality_left`.

## References

* Mathlib's `Over.mapPullbackAdj` and the cartesian-monoidal structure on `Over.pullback` provide
  the point identification and its compatibility with multiplication.
-/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The adjunction between postcomposition and pullback identifies points of a base-changed group
scheme with points of the original group scheme over the same test scheme viewed over the old
base. This identification is multiplicative. -/
noncomputable def baseChangePointMulEquiv
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y) :
    (T ⟶ ((Over.pullback s).mapGrp.obj G).X) ≃*
      ((Over.map s).obj T ⟶ G.X) :=
  ((Over.mapPullbackAdj s).homMulEquivOfMonObj T G.X).symm

/-- The point-group equivalence is the underlying pullback-adjunction equivalence. -/
@[simp]
theorem baseChangePointMulEquiv_apply
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    baseChangePointMulEquiv s G T p =
      ((Over.mapPullbackAdj s).homEquiv T G.X).symm p :=
  Adjunction.homMulEquivOfMonObj_symm_apply (Over.mapPullbackAdj s) (P := G.X) p

/-- The inverse point-group equivalence is the forward pullback-adjunction equivalence. -/
@[simp]
theorem baseChangePointMulEquiv_symm_apply
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : (Over.map s).obj T ⟶ G.X) :
    (baseChangePointMulEquiv s G T).symm p =
      (Over.mapPullbackAdj s).homEquiv T G.X p :=
  Adjunction.homMulEquivOfMonObj_apply (Over.mapPullbackAdj s) (P := G.X) p

/-- The underlying morphism of the point of `G` attached to a point of the base change is
postcomposition with the first pullback projection. -/
theorem baseChangePointMulEquiv_apply_left
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    (baseChangePointMulEquiv s G T p).left = p.left ≫ Limits.pullback.fst G.X.hom s :=
  (congrArg Over.Hom.left (baseChangePointMulEquiv_apply s G T p)).trans
    (Over.mapPullbackAdj_homEquiv_symm_left s G.X T p)

/-- Combining `baseChangePointMulEquiv` with an isomorphism `e : Z ≅ (Over.map s).obj T` in
`Over X` identifies `T`-points of the base change of `G` with `Z`-points of `G`. -/
noncomputable def baseChangePointMulEquivOfIso (s : Y ⟶ X) (G : Grp (Over X))
    {T : Over Y} {Z : Over X} (e : Z ≅ (Over.map s).obj T) :
    (T ⟶ ((Over.pullback s).mapGrp.obj G).X) ≃* (Z ⟶ G.X) :=
  (baseChangePointMulEquiv s G T).trans (((yonedaGrpObj G.X).mapIso e.op).groupIsoToMulEquiv)

/-- The isomorphism-adjusted point equivalence precomposes with `e.hom` and postcomposes with
the first pullback projection. -/
@[simp]
theorem baseChangePointMulEquivOfIso_apply_left (s : Y ⟶ X) (G : Grp (Over X))
    {T : Over Y} {Z : Over X} (e : Z ≅ (Over.map s).obj T)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    (baseChangePointMulEquivOfIso s G e p).left =
      e.hom.left ≫ p.left ≫ Limits.pullback.fst G.X.hom s := by
  let q := baseChangePointMulEquiv s G T p
  have h : baseChangePointMulEquivOfIso s G e p = e.hom ≫ q := by
    have happly : ((yonedaGrpObj G.X).mapIso e.op).groupIsoToMulEquiv q =
        ((yonedaGrpObj G.X).mapIso e.op).hom q := by
      simp only [Iso.groupIsoToMulEquiv, MonoidHom.toMulEquiv_apply]
    refine (MulEquiv.trans_apply (baseChangePointMulEquiv s G T) _ p).trans
      (happly.trans ?_)
    rw [Functor.mapIso_hom]
    -- The Yoneda group functor acts by precomposition.
    rfl
  rw [h, Over.comp_left, baseChangePointMulEquiv_apply_left]

/-- Sections of the base change over its new base are the points of the original group scheme
with values in the new base. -/
noncomputable def baseChangeSectionMulEquiv (s : Y ⟶ X) (G : Grp (Over X)) :
    (𝟙_ (Over Y) ⟶ ((Over.pullback s).mapGrp.obj G).X) ≃* (Over.mk s ⟶ G.X) :=
  baseChangePointMulEquivOfIso s G
    (Over.isoMk (Iso.refl _) (by simp [Over.tensorUnit_hom]))

/-- The section equivalence projects the point along the first pullback projection. -/
@[simp]
theorem baseChangeSectionMulEquiv_apply_left (s : Y ⟶ X) (G : Grp (Over X))
    (P : 𝟙_ (Over Y) ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    (baseChangeSectionMulEquiv s G P).left = P.left ≫ Limits.pullback.fst G.X.hom s := by
  simp [baseChangeSectionMulEquiv]

/-- The identity point of a base change projects to the identity point of the original group
scheme. -/
theorem pullback_mapGrp_one_left_fst (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y) :
    (1 : T ⟶ ((Over.pullback s).mapGrp.obj G).X).left ≫ Limits.pullback.fst G.X.hom s =
      T.hom ≫ s ≫ η[G.X].left := by
  rw [← baseChangePointMulEquiv_apply_left, map_one, Hom.one_def, Over.comp_left]
  simp

/-- The product of two points of a base change projects to the product of their projections in
the original group scheme. -/
theorem pullback_mapGrp_mul_left_fst (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p q : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    (p * q).left ≫ Limits.pullback.fst G.X.hom s =
      Limits.pullback.lift (p.left ≫ Limits.pullback.fst G.X.hom s)
          (q.left ≫ Limits.pullback.fst G.X.hom s)
          (by rw [← baseChangePointMulEquiv_apply_left, ← baseChangePointMulEquiv_apply_left,
            Over.w, Over.w]) ≫
        μ[G.X].left := by
  rw [← baseChangePointMulEquiv_apply_left, map_mul, Hom.mul_def, Over.comp_left]
  refine congrArg (· ≫ μ[G.X].left) (Limits.pullback.hom_ext ?_ ?_) <;>
    simp only [Over.lift_left, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
      baseChangePointMulEquiv_apply_left]

/-- The inverse of a point of a base change projects to the inverse of its projection in the
original group scheme. -/
theorem pullback_mapGrp_inv_left_fst (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    p⁻¹.left ≫ Limits.pullback.fst G.X.hom s =
      p.left ≫ Limits.pullback.fst G.X.hom s ≫ ι[G.X].left := by
  rw [← baseChangePointMulEquiv_apply_left, map_inv, Hom.inv_def, Over.comp_left,
    baseChangePointMulEquiv_apply_left]
  -- `rw` cannot see through the type of `p.left`, so reassociate by unification
  exact Category.assoc _ _ _

/-- Restriction along a map of test schemes commutes with the point-group equivalence. -/
theorem baseChangePointMulEquiv_naturality_left
    (s : Y ⟶ X) (G : Grp (Over X)) {T U : Over Y} (f : U ⟶ T)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    baseChangePointMulEquiv s G U (f ≫ p) =
      (Over.map s).map f ≫ baseChangePointMulEquiv s G T p := by
  simp only [baseChangePointMulEquiv_apply]
  exact (Over.mapPullbackAdj s).homEquiv_naturality_left_symm f p

/-- The point-group equivalence intertwines the pullback of a morphism `f` between the underlying
schemes of two group schemes with `f`. The morphism `f` need not be a homomorphism. -/
theorem baseChangePointMulEquiv_naturality_right
    (s : Y ⟶ X) {G H : Grp (Over X)} (T : Over Y) (f : G.X ⟶ H.X)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    baseChangePointMulEquiv s H T (p ≫ (Over.pullback s).map f) =
      baseChangePointMulEquiv s G T p ≫ f := by
  simp only [baseChangePointMulEquiv_apply]
  exact (Over.mapPullbackAdj s).homEquiv_naturality_right_symm p f

section GrpObj

open scoped CategoryTheory.Obj

variable (s : Y ⟶ X) {G : Over X} [GrpObj G] {T : Scheme.{u}} {t : T ⟶ Y}

/-- The point of `G` over `t ≫ s` attached to a point `y` of the base change of `G` along `s` over
`t` has underlying morphism `y.left` followed by the first projection. This is
`baseChangePointMulEquiv_apply_left` for `Grp.mk G`, whose base change has underlying object
`(Over.pullback s).obj G` by definition. -/
theorem baseChangePointMulEquiv_grpMk_apply_left (y : Over.mk t ⟶ (Over.pullback s).obj G) :
    (baseChangePointMulEquiv s (Grp.mk G) (Over.mk t) y).left =
      y.left ≫ Limits.pullback.fst G.hom s :=
  baseChangePointMulEquiv_apply_left s (Grp.mk G) (Over.mk t) y

/-- The unit point of the base change of `G` along `s` over `t` projects to the unit point of `G`
over `t ≫ s`. -/
theorem pullback_one_left_fst :
    (1 : Over.mk t ⟶ (Over.pullback s).obj G).left ≫ Limits.pullback.fst G.hom s =
      (1 : Over.mk (t ≫ s) ⟶ G).left :=
  (baseChangePointMulEquiv_grpMk_apply_left s 1).symm.trans
    (congrArg Over.Hom.left (map_one (baseChangePointMulEquiv s (Grp.mk G) (Over.mk t))))

/-- The multiplication of the base change of `G` along `s` projects to the multiplication of `G`:
on `(G ×_X Y) ×_Y (G ×_X Y)`, it is the product in `G` of the projections of the two factors. -/
theorem pullback_mul_left_fst :
    μ[((Over.pullback s).mapGrp.obj (Grp.mk G)).X].left ≫ Limits.pullback.fst G.hom s =
      Limits.pullback.map _ _ _ _ (Limits.pullback.fst G.hom s) (Limits.pullback.fst G.hom s) s
        Limits.pullback.condition.symm Limits.pullback.condition.symm ≫ μ[G].left := by
  have h := pullback_mapGrp_mul_left_fst s (Grp.mk G) _
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _)
  rw [Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
  refine h.trans (congrArg (· ≫ μ[G].left) (Limits.pullback.hom_ext ?_ ?_))
  -- `simp only [Over.fst_left, Limits.pullback.map, Limits.pullback.lift_fst]` does not apply:
  -- the left side projects from the pullback of `((Over.pullback s).mapGrp.obj (Grp.mk G)).X.hom`,
  -- which is `Limits.pullback.snd G.hom s` only after unfolding `mapGrp.obj`. The terms below rely
  -- on that unfolding, and on `Limits.pullback.map` unfolding to `Limits.pullback.lift`.
  · exact (Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm
  · exact (Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm

end GrpObj

/-- Pullback of group schemes along an arbitrary base morphism preserves finite limits. In
particular, it preserves kernels. -/
noncomputable instance pullbackMapGrp_preservesFiniteLimits (s : Y ⟶ X) :
    Limits.PreservesFiniteLimits (Over.pullback s).mapGrp :=
  -- Forgetting the group structure after the lifted pullback functor is definitionally the same
  -- functor as first forgetting and then applying pullback in the over category.
  have : Limits.PreservesFiniteLimits ((Over.pullback s).mapGrp ⋙ Grp.forget (Over Y)) :=
    ⟨fun J _ _ ↦ inferInstanceAs
      (Limits.PreservesLimitsOfShape J (Grp.forget (Over X) ⋙ Over.pullback s))⟩
  have : Limits.ReflectsFiniteLimits (Grp.forget (Over Y)) := ⟨fun _ _ _ ↦ inferInstance⟩
  Limits.preservesFiniteLimits_of_reflects_of_preserves _ (Grp.forget (Over Y))

/-- The base change of a group scheme affine over `X` is affine over the new base `Y`. -/
instance isAffineHom_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X))
    [IsAffineHom G.X.hom] : IsAffineHom ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (IsAffineHom ((Over.pullback s).obj G.X).hom)

/-- The base change of a group scheme locally of finite type over `X` is locally of finite type
over the new base `Y`. -/
instance locallyOfFiniteType_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X))
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom s))

/-- The base change of a homomorphism of group schemes whose underlying morphism is an open
immersion is again an open immersion. -/
instance isOpenImmersion_pullback_mapGrp_map (s : Y ⟶ X) {G K : Grp (Over X)} (i : K ⟶ G)
    [IsOpenImmersion i.hom.hom.left] :
    IsOpenImmersion ((Over.pullback s).mapGrp.map i).hom.hom.left :=
  MorphismProperty.overPullbackMap (P := @IsOpenImmersion) s i.hom.hom inferInstance

/-- The base change of a flat group scheme over `X` is flat over the new base `Y`. -/
instance flat_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X)) [Flat G.X.hom] :
    Flat ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd G.X.hom s))

/-- The base change of a group scheme locally of finite presentation over `X` is locally of finite
presentation over the new base `Y`. -/
instance locallyOfFinitePresentation_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X))
    [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom s))

/-- The base change of a smooth group scheme over `X` is smooth over the new base `Y`. -/
instance smooth_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X)) [Smooth G.X.hom] :
    Smooth ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom s))

/-- The base change of a group scheme over `X` which is smooth of relative dimension `g` is smooth
of relative dimension `g` over the new base `Y`. -/
instance smoothOfRelativeDimension_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (g : ℕ)
    (G : Grp (Over X)) [SmoothOfRelativeDimension g G.X.hom] :
    SmoothOfRelativeDimension g ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (SmoothOfRelativeDimension g (Limits.pullback.snd G.X.hom s))

/-- The base change of a smooth commutative group scheme over `X` is smooth over the new base `Y`.
-/
instance smooth_pullback_mapCommGrp_obj_X_hom (s : Y ⟶ X) (G : CommGrp (Over X)) [Smooth G.X.hom] :
    Smooth ((Over.pullback s).mapCommGrp.obj G).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom s))

/-- The base change of a commutative group scheme over `X` which is smooth of relative dimension `g`
is smooth of relative dimension `g` over the new base `Y`. -/
instance smoothOfRelativeDimension_pullback_mapCommGrp_obj_X_hom (s : Y ⟶ X) (g : ℕ)
    (G : CommGrp (Over X)) [SmoothOfRelativeDimension g G.X.hom] :
    SmoothOfRelativeDimension g ((Over.pullback s).mapCommGrp.obj G).X.hom :=
  inferInstanceAs (SmoothOfRelativeDimension g (Limits.pullback.snd G.X.hom s))

/-- The base change of a quasi-compact homomorphism of commutative group schemes is
quasi-compact. -/
instance quasiCompact_pullback_mapCommGrp_map (s : Y ⟶ X) {A B : CommGrp (Over X)} (f : A ⟶ B)
    [QuasiCompact f.hom.hom.hom.left] :
    QuasiCompact ((Over.pullback s).mapCommGrp.map f).hom.hom.hom.left :=
  MorphismProperty.overPullbackMap _ _ ‹_›

/-- The base change of a flat homomorphism of commutative group schemes is flat. -/
instance flat_pullback_mapCommGrp_map (s : Y ⟶ X) {A B : CommGrp (Over X)} (f : A ⟶ B)
    [Flat f.hom.hom.hom.left] : Flat ((Over.pullback s).mapCommGrp.map f).hom.hom.hom.left :=
  MorphismProperty.overPullbackMap _ _ ‹_›

/-- The base change of a surjective homomorphism of commutative group schemes is surjective. -/
instance surjective_pullback_mapCommGrp_map (s : Y ⟶ X) {A B : CommGrp (Over X)} (f : A ⟶ B)
    [Surjective f.hom.hom.hom.left] :
    Surjective ((Over.pullback s).mapCommGrp.map f).hom.hom.hom.left :=
  MorphismProperty.overPullbackMap _ _ ‹_›

/-- The base change of an étale group scheme over `X` is étale over the new base `Y`. -/
instance etale_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X)) [Etale G.X.hom] :
    Etale ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (Etale (Limits.pullback.snd G.X.hom s))

/-- The base change of a finite group scheme over `X` is finite over the new base `Y`. -/
instance isFinite_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X)) [IsFinite G.X.hom] :
    IsFinite ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (IsFinite (Limits.pullback.snd G.X.hom s))

/-- The base change of a proper group scheme over `X` is proper over the new base `Y`. -/
instance isProper_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X)) [IsProper G.X.hom] :
    IsProper ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (IsProper (Limits.pullback.snd G.X.hom s))

/-- The base change of a quasi-compact group scheme over `X` is quasi-compact over the new base
`Y`. -/
instance quasiCompact_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X))
    [QuasiCompact G.X.hom] : QuasiCompact ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (QuasiCompact (Limits.pullback.snd G.X.hom s))

/-- The base change of a quasi-separated group scheme over `X` is quasi-separated over the new base
`Y`. -/
instance quasiSeparated_pullback_mapGrp_obj_X_hom (s : Y ⟶ X) (G : Grp (Over X))
    [QuasiSeparated G.X.hom] : QuasiSeparated ((Over.pullback s).mapGrp.obj G).X.hom :=
  inferInstanceAs (QuasiSeparated (Limits.pullback.snd G.X.hom s))

/-- **Being killed by `n` is local on the base.** If the base changes of a group scheme `G` over `X`
to the members of an open cover of `X` are killed by `n`, then so is `G`: the `n`-th power of every
point of `G` is the unit. -/
theorem _root_.CategoryTheory.Grp.pow_eq_one_of_openCover (G : Grp (Over X)) (𝒰 : X.OpenCover)
    {n : ℕ} (hn : ∀ i, (𝟙 ((Over.pullback (𝒰.f i)).mapGrp.obj G).X) ^ n = 1)
    {T : Over X} (x : T ⟶ G.X) : x ^ n = 1 := by
  -- It suffices to treat the universal point, the identity of `G`.
  suffices h : (𝟙 G.X) ^ n = 1 by
    rw [← Category.comp_id x, ← MonObj.comp_pow, h, MonObj.comp_one]
  refine 𝒰.over_hom_ext fun i ↦ ?_
  rw [← Functor.homMonoidHom_apply, map_pow, Functor.homMonoidHom_apply,
    CategoryTheory.Functor.map_id, Functor.map_one]
  -- `mapGrp` puts the image group law on `(Over.pullback _).obj G.X`, by definition
  exact hn i

end TauCeti.GroupScheme
