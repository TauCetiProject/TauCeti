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
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange

/-!
# Geometric properties of base change of group schemes

The base change of a group scheme `G` over `X` along `s : Y ⟶ X` is the pullback functor on the
over category, lifted to group objects. For the group of points use the inverse of
`CategoryTheory.Adjunction.homMulEquivOfMonObj` for `Over.mapPullbackAdj s`.
Base change preserves finite limits, affineness, flatness, local finite presentation,
local finiteness of type, smoothness, étaleness, finiteness, properness, quasi-compactness and
quasi-separatedness over the base, and base change of a homomorphism preserves
being an open immersion. For the open-cover criteria for equality of homomorphisms and for being
a homomorphism, see `CategoryTheory.Precoverage.ZeroHypercover.grp_hom_ext` and
`CategoryTheory.Precoverage.ZeroHypercover.isMonHom_of_pullback` in
`TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom`.

## Main declarations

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
  of group schemes that is an open immersion is an open immersion.

The former proof of naturality in the test scheme, now supplied by adjunction naturality,
was adapted from Axel Delaval, Jie Xu, and Shitan Xu's
Jacobian library, release `baef7723da528551b7d2f93bd9a9a53303b04dbc`,
`Jacobian/AlgebraicGeometry/BaseChange/GroupPoints.lean`, declaration
`AlgebraicGeometry.baseChangeHomMulEquiv_naturality_left`.

## References

* Mathlib's `Over.mapPullbackAdj` and the cartesian-monoidal structure on `Over.pullback` provide
  the point identification and its compatibility with multiplication.
-/

public section

open CategoryTheory
namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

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

end TauCeti.GroupScheme
