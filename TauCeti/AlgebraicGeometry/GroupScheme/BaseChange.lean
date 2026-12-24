/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Points of the base change of a group scheme

The base change of a group scheme `G` over `X` along `s : Y ⟶ X` is the pullback functor on the
over category, lifted to group objects. This file identifies the points of the base change with
points of `G` over the same test scheme viewed over the old base, through the pullback
adjunction, and shows that this identification is multiplicative. On underlying morphisms, the
identity, product and inverse of points of the base change project to those of `G`. Base change
of group schemes preserves finite limits, and affineness, flatness, local finite presentation,
local finiteness of type and smoothness over the base, and base change of a homomorphism preserves
being an open immersion. Homomorphisms of group schemes over `S` that agree after base change to
the members of an open cover of `S` are equal, and being a homomorphism of monoid objects over `S`
is local on `S`.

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
* `TauCeti.GroupScheme.pullbackMapGrp_preservesFiniteLimits`: base change of group schemes
  preserves finite limits.
* `TauCeti.GroupScheme.isAffineHom_pullback_mapGrp_obj_X_hom`,
  `TauCeti.GroupScheme.locallyOfFiniteType_pullback_mapGrp_obj_X_hom`: base change of group
  schemes preserves affineness and local finiteness of type over the base. The instances
  `flat_pullback_mapGrp_obj_X_hom`, `locallyOfFinitePresentation_pullback_mapGrp_obj_X_hom` and
  `smooth_pullback_mapGrp_obj_X_hom` do the same for flatness, local finite presentation and
  smoothness.
* `TauCeti.GroupScheme.isOpenImmersion_pullback_mapGrp_map`: the base change of a homomorphism
  of group schemes that is an open immersion is an open immersion.
* `AlgebraicGeometry.Scheme.OpenCover.grp_hom_ext`: homomorphisms of group schemes are determined
  by their base changes to the members of an open cover of the base.
* `AlgebraicGeometry.Scheme.OpenCover.isMonHom_of_isMonHom_pullback_map`: a morphism between
  monoid objects over `S` whose base changes to the members of an open cover of `S` are
  homomorphisms is a homomorphism.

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
open scoped CategoryTheory.MonObj
namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry

universe u v

variable {X Y : Scheme.{u}}

/-- The adjunction between postcomposition and pullback identifies points of a base-changed group
scheme with points of the original group scheme over the same test scheme viewed over the old
base. This identification is multiplicative. -/
noncomputable def baseChangePointMulEquiv
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y) :
    (T ⟶ ((Over.pullback s).mapGrp.obj G).X) ≃*
      ((Over.map s).obj T ⟶ G.X) where
  toFun p := ((Over.mapPullbackAdj s).homEquiv T G.X).symm p
  invFun p := (Over.mapPullbackAdj s).homEquiv T G.X p
  left_inv := (Over.mapPullbackAdj s).homEquiv T G.X |>.right_inv
  right_inv := (Over.mapPullbackAdj s).homEquiv T G.X |>.left_inv
  map_mul' p q := Over.mapPullbackAdj_homEquiv_symm_mul s p q

/-- The point-group equivalence is the underlying pullback-adjunction equivalence. -/
@[simp]
theorem baseChangePointMulEquiv_apply
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    baseChangePointMulEquiv s G T p =
      ((Over.mapPullbackAdj s).homEquiv T G.X).symm p := (rfl)

/-- The inverse point-group equivalence is the forward pullback-adjunction equivalence. -/
@[simp]
theorem baseChangePointMulEquiv_symm_apply
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : (Over.map s).obj T ⟶ G.X) :
    (baseChangePointMulEquiv s G T).symm p =
      (Over.mapPullbackAdj s).homEquiv T G.X p := (rfl)

/-- The underlying morphism of the point of `G` attached to a point of the base change is
postcomposition with the first pullback projection. -/
theorem baseChangePointMulEquiv_apply_left
    (s : Y ⟶ X) (G : Grp (Over X)) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    (baseChangePointMulEquiv s G T p).left = p.left ≫ Limits.pullback.fst G.X.hom s :=
  Over.mapPullbackAdj_homEquiv_symm_left s G.X T p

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

/-- The point-group equivalence is natural in the group scheme: base change of a homomorphism
`f : G ⟶ H` acts on points as `f`. -/
theorem baseChangePointMulEquiv_naturality_right
    (s : Y ⟶ X) {G H : Grp (Over X)} (f : G ⟶ H) (T : Over Y)
    (p : T ⟶ ((Over.pullback s).mapGrp.obj G).X) :
    baseChangePointMulEquiv s H T (p ≫ ((Over.pullback s).mapGrp.map f).hom.hom) =
      baseChangePointMulEquiv s G T p ≫ f.hom.hom := by
  simp only [baseChangePointMulEquiv_apply]
  exact (Over.mapPullbackAdj s).homEquiv_naturality_right_symm p f.hom.hom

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

end TauCeti.GroupScheme

namespace AlgebraicGeometry.Scheme.OpenCover

/-- Homomorphisms of group schemes over `S` that agree after base change to the members of an open
cover `𝒰` of `S` are equal. -/
theorem grp_hom_ext {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) {G H : Grp (Over S)} {a b : G ⟶ H}
    (h : ∀ i, (Over.pullback (𝒰.f i)).mapGrp.map a = (Over.pullback (𝒰.f i)).mapGrp.map b) :
    a = b := by
  apply Grp.hom_ext
  exact 𝒰.hom_ext_of_counit fun i ↦
    (Over.pullback_map_eq_map_iff_counit_comp_eq _ _ _).mp congr($(h i).hom.hom)

open scoped CategoryTheory.Obj in
/-- Being a homomorphism of monoid objects over `S` is local on `S`: a morphism `a : G ⟶ H`
between monoid objects over `S` is a homomorphism as soon as its base changes to the members of an
open cover `𝒰` of `S` are. -/
theorem isMonHom_of_isMonHom_pullback_map {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) {G H : Over S}
    [MonObj G] [MonObj H] (a : G ⟶ H) [∀ i, IsMonHom ((Over.pullback (𝒰.f i)).map a)] :
    IsMonHom a := by
  -- Base change along `𝒰.f i` is strong monoidal, so its unit and multiplication comparison maps
  -- can be cancelled from the homomorphism conditions of the base change of `a`.
  constructor
  · refine 𝒰.hom_ext_of_counit fun i ↦ ?_
    rw [← Over.pullback_map_eq_map_iff_counit_comp_eq, Functor.map_comp,
      ← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback (𝒰.f i)))]
    simpa only [Functor.obj.η_def, Category.assoc] using
      IsMonHom.one_hom ((Over.pullback (𝒰.f i)).map a)
  · refine 𝒰.hom_ext_of_counit fun i ↦ ?_
    rw [← Over.pullback_map_eq_map_iff_counit_comp_eq, Functor.map_comp, Functor.map_comp,
      ← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback (𝒰.f i)) G G)]
    simpa only [Functor.obj.μ_def, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc] using
      IsMonHom.mul_hom ((Over.pullback (𝒰.f i)).map a)

end AlgebraicGeometry.Scheme.OpenCover
