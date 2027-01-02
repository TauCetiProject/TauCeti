/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject

/-!
# Restricting a groupoid object along a functor

A groupoid object `G = (X, R, s, t, e, c, i)` in presheaves of sets on `C` restricts along a functor
`P : D ⥤ C` to a groupoid object in presheaves on `D`, whose sections over `T` are those of `G` over
`P.obj T`.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.precomp P G`: the restriction of `G` along `P`.

## References

* [Stacks Project, Section 39.13](https://stacks.math.columbia.edu/tag/022L)
-/

public section

universe w v₁ v u₁ u

open CategoryTheory

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The restriction of a groupoid object `G` in presheaves on `C` along a functor `P : D ⥤ C`: its
sections over `T` are the sections of `G` over `P.obj T`. It is an abbreviation because its sections
are, by definition, sections of `G`. -/
abbrev GroupoidObject.precomp {D : Type u₁} [Category.{v₁} D] (P : D ⥤ C)
    (G : GroupoidObject.{w} C) : GroupoidObject.{w} D where
  X := P.op ⋙ G.X
  R := P.op ⋙ G.R
  s := P.op.whiskerLeft G.s
  t := P.op.whiskerLeft G.t
  e := P.op.whiskerLeft G.e
  i := P.op.whiskerLeft G.i
  c _ f g h := G.c f g h
  map_c _ _ φ := G.map_c (P.op.map φ)
  s_e _ := G.s_e (U := P.op.obj _)
  t_e _ := G.t_e (U := P.op.obj _)
  s_c _ := G.s_c (U := P.op.obj _)
  t_c _ := G.t_c (U := P.op.obj _)
  e_c _ := G.e_c (U := P.op.obj _)
  c_e _ := G.c_e (U := P.op.obj _)
  c_assoc _ := G.c_assoc (U := P.op.obj _)
  s_i _ := G.s_i (U := P.op.obj _)
  t_i _ := G.t_i (U := P.op.obj _)
  c_i _ := G.c_i (U := P.op.obj _)
  i_c _ := G.i_c (U := P.op.obj _)

end TauCeti.CategoryTheory
