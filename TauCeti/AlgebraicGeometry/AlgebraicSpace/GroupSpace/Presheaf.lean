/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.GroupSpace.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Grp

/-!
# The group algebraic space of a presheaf of groups

Let `P` be a presheaf of groups on schemes over `S` whose underlying presheaf of sets is an
algebraic space over `S`. Then the presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` on schemes, with its
projection to `h_S` and the group law of `P` in the fibres, is a group algebraic space over `S`
(`TauCeti.AlgebraicGeometry.Groups.GroupSpace.ofPresheaf`). Its group of points with values in a
scheme `Y` over `S` is `P Y` (`CategoryTheory.Over.sigmaPointsMulEquiv`), and its base change along
`q : S' ⟶ S` is the group algebraic space of the restriction of `P` to schemes over `S'`
(`CategoryTheory.Over.sigmaGrpRestrictIso`).

Homomorphisms of group algebraic spaces are the morphisms of the underlying group objects
`GroupSpace.toGrp`. By `CategoryTheory.Over.fullyFaithfulSigmaGrp`, those between the group
algebraic spaces of `P` and `Q` are the homomorphisms of presheaves of groups `P ⟶ Q`.

## References

* [Stacks Project, Definition 78.5.1](https://stacks.math.columbia.edu/tag/043H), group algebraic
  spaces.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace TauCeti.AlgebraicGeometry.Groups.GroupSpace

open Spaces _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

variable (P : (Over S)ᵒᵖ ⥤ GrpCat.{u}) (h : IsAlgebraicSpaceOver S (P ⋙ forget GrpCat))

/-- **The group algebraic space of a presheaf of groups** `P` on schemes over `S` whose underlying
presheaf of sets is an algebraic space over `S`: the total presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)`
with the group law of `P` in the fibres over `h_S`. -/
@[expose]
noncomputable def ofPresheaf : GroupSpace S where
  obj := Over.sigmaOver (P ⋙ forget GrpCat)
  isSpace := (isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 h
  grp := Over.grpObjSigmaOver P

/-- The presheaf over `h_S` underlying `ofPresheaf P h` is the total presheaf of `P`. -/
@[simp]
lemma ofPresheaf_obj : (ofPresheaf P h).obj = Over.sigmaOver (P ⋙ forget GrpCat) :=
  rfl

/-- The group object underlying `ofPresheaf P h` is the value of the functor `Over.sigmaGrp`. -/
lemma toGrp_ofPresheaf : (ofPresheaf P h).toGrp = (Over.sigmaGrp S).obj P :=
  rfl

end TauCeti.AlgebraicGeometry.Groups.GroupSpace
