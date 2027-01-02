/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Monoid
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of a group scheme with the base as the first factor

For a group scheme `G` over `S` and a morphism `g : S' ⟶ S`, the monoid structure
`TauCeti.GroupScheme.baseChangeMonObj` on `S' ×_S G` over `S'` is a group structure. Its inverse is
transported from the base change `(Over.pullback g).obj G` along the pullback symmetry
`G ×_S S' ≅ S' ×_S G`. On points and under the projection to `G` it is the inverse of `G`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}} {G : Over S} [GrpObj G] (g : S' ⟶ S)

/-- The group structure on `S' ×_S G` over `S'` that extends the monoid structure
`baseChangeMonObj g`. -/
abbrev baseChangeGrpObj : GrpObj (Over.mk (pullback.fst g G.hom)) :=
  let e : (Over.pullback g).obj G ≅ Over.mk (pullback.fst g G.hom) :=
    Over.isoMk (pullbackSymmetry _ _) (by simp)
  let m := GrpObj.ofIso e
  -- Both multiplications are transported along `e`; only the units are written differently.
  have h : m.one = (baseChangeMonObj g).one :=
    congrArg (·.one) (MonObj.ext m.toMonObj (baseChangeMonObj g) rfl)
  { baseChangeMonObj g with
    inv := m.inv
    left_inv := m.left_inv.trans (congrArg (toUnit _ ≫ ·) h)
    right_inv := m.right_inv.trans (congrArg (toUnit _ ≫ ·) h) }

attribute [local instance] baseChangeGrpObj

/-- The inverse on `S' ×_S G` lies over `S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeGrpObj_inv_left_fst :
    ι[Over.mk (pullback.fst g G.hom)].left ≫ pullback.fst g G.hom = pullback.fst g G.hom :=
  Over.w ι[Over.mk (pullback.fst g G.hom)]

/-- The inverse on `S' ×_S G` projects to the inverse on `G` applied to the projection. -/
@[reassoc (attr := simp)]
theorem baseChangeGrpObj_inv_left_snd :
    ι[Over.mk (pullback.fst g G.hom)].left ≫ pullback.snd g G.hom =
      pullback.snd g G.hom ≫ ι[G].left :=
  Over.inv_left_comp_of_mul_left_comp (G' := Over.mk (pullback.fst g G.hom))
    pullback.condition.symm (baseChangeMonObj_mul_left_snd g)

/-- The point of `G` underlying the inverse of a point of `S' ×_S G` is the inverse of the
underlying point. -/
@[simp]
theorem baseChangePointToBase_inv {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g G.hom)) :
    baseChangePointToBase G.hom g x⁻¹ =
      Inv.inv (α := (Over.map g).obj T ⟶ G) (baseChangePointToBase G.hom g x) := by
  refine eq_inv_of_mul_eq_one_left (G := (Over.map g).obj T ⟶ G) ?_
  rw [← baseChangePointToBase_mul, inv_mul_cancel, baseChangePointToBase_one]

/-- Left-ordered base change preserves inverses of points of a group scheme. -/
@[simp]
theorem _root_.CategoryTheory.Over.pullbackLeftHom_inv {T : Over S} (x : T ⟶ G) :
    Over.pullbackLeftHom g x⁻¹ = (Over.pullbackLeftHom g x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Over.pullbackLeftHom_mul, inv_mul_cancel, Over.pullbackLeftHom_one]

end

end TauCeti.GroupScheme
