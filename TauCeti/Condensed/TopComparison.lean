/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.TopComparison
public import Mathlib.Topology.Category.TopCat.ULift

/-!
# Sections of the condensed set of a topological space

Mathlib defines the condensed set `TopCat.toCondensedSet` for topological spaces in
`Type (u + 1)`. A space `X` in `Type u`, for instance a topological group that is tested on compact
Hausdorff spaces in the same universe, has the condensed set of `ULift X`. Its sections over a
compact Hausdorff space `S` are the continuous maps `S → X`.

## Main definitions

* `TauCeti.toCondensedSetSectionEquiv`: the continuous maps `S → X` are the sections over `S` of the
  condensed set of `X`, naturally in `S` (`TauCeti.map_toCondensedSetSectionEquiv`) and in `X`
  (`ContinuousMap.toCondensedSetMap_app`).
* `ContinuousMap.toCondensedSetMap`: the morphism of condensed sets of a continuous map `X → Y`.
-/

public section

universe u

open CategoryTheory Opposite

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {S T : CompHaus.{u}}

/-- The continuous maps `S → X` are the sections over `S` of the condensed set of `X`. -/
-- By the definition of `TopCat.toCondensedSet`, the sections over `S` are the continuous maps from
-- `S` to `ULift X`.
def toCondensedSetSectionEquiv :
    C(S, X) ≃ (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.obj (op S) :=
  ((Homeomorph.refl S).arrowCongr Homeomorph.ulift.symm).toEquiv

/-- The section of a continuous map `g : S → X`, as a continuous map `S → ULift X`, is `g`. -/
@[simp]
theorem toCondensedSetSectionEquiv_apply (g : C(S, X)) (s : S) :
    DFunLike.coe (F := C(S, ULift.{u + 1} X)) (toCondensedSetSectionEquiv g) s = ULift.up (g s) :=
  (rfl)

/-- The continuous map of a section, which is a continuous map `S → ULift X`, has the same
values. -/
@[simp]
theorem toCondensedSetSectionEquiv_symm_apply
    (g : (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.obj (op S)) (s : S) :
    toCondensedSetSectionEquiv.symm g s =
      (DFunLike.coe (F := C(S, ULift.{u + 1} X)) g s).down := (rfl)

/-- Restriction of a section of the condensed set of `X` along `π` is composition with `π`. -/
-- Not a simp lemma: `simp` unfolds the restriction maps of `TopCat.toCondensedSet`.
theorem map_toCondensedSetSectionEquiv (π : T ⟶ S) (g : C(S, X)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.map π.op (toCondensedSetSectionEquiv g) =
      toCondensedSetSectionEquiv (g.comp π.hom.hom) := (rfl)

end TauCeti

namespace ContinuousMap

open TauCeti

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {S : CompHaus.{u}}

/-- The morphism of condensed sets of a continuous map `f : X → Y`. -/
-- The source and the target are written with `ULift`, as in `TauCeti.toCondensedSetSectionEquiv`.
-- They are the objects `TopCat.uliftFunctor.obj` of `X` and `Y` by definition, but not
-- syntactically.
noncomputable def toCondensedSetMap (f : C(X, Y)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ (TopCat.of (ULift.{u + 1} Y)).toCondensedSet :=
  topCatToCondensedSet.map (TopCat.uliftFunctor.{u + 1}.map (TopCat.ofHom f))

/-- The morphism of condensed sets of `f` is the image of `f` under Mathlib's functors. -/
theorem toCondensedSetMap_def (f : C(X, Y)) : f.toCondensedSetMap =
    topCatToCondensedSet.map (TopCat.uliftFunctor.{u + 1}.map (TopCat.ofHom f)) := (rfl)

/-- The morphism of condensed sets of a continuous map `f : X → Y` acts on sections by composition
with `f`. -/
@[simp]
theorem toCondensedSetMap_app (f : C(X, Y)) (g : C(S, X)) :
    f.toCondensedSetMap.hom.app (op S) (toCondensedSetSectionEquiv g) =
      toCondensedSetSectionEquiv (f.comp g) := (rfl)

@[simp]
theorem toCondensedSetMap_id : (ContinuousMap.id X).toCondensedSetMap = 𝟙 _ :=
  (TopCat.uliftFunctor.{u + 1} ⋙ topCatToCondensedSet).map_id (TopCat.of X)

@[simp, reassoc]
theorem toCondensedSetMap_comp {Z : Type u} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (g.comp f).toCondensedSetMap = f.toCondensedSetMap ≫ g.toCondensedSetMap :=
  (TopCat.uliftFunctor.{u + 1} ⋙ topCatToCondensedSet).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

end ContinuousMap
