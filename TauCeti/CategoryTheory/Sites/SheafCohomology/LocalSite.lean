/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Category.Grp.Projective

/-!
# Positive-degree cohomology on local sites

On a `w`-locally small local site the global sections functor of sheaves of abelian groups in
`AddCommGrpCat.{w}` is a left adjoint, by Mathlib's
`GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint`, so it preserves epimorphisms.
Its left adjoint, the constant sheaf functor, therefore sends the projective group `ℤ` to a
projective sheaf, through Mathlib's `constantSheafΓAdj` and `Adjunction.map_projective`. Sheaf
cohomology is `Ext` out of that constant sheaf, so it vanishes in positive degrees by Mathlib's
`Abelian.Ext.subsingleton_of_projective`.

This is the standard argument for the small étale site of a separably closed field, stated for
every `w`-locally small local site `J` on which sheaves in `AddCommGrpCat.{w}` admit
sheafification (`HasSheafify J AddCommGrpCat.{w}`) and whose abelian sheaf category has `Ext`
groups (`HasExt (Sheaf J AddCommGrpCat.{w})`). Examples are that étale site
(`AlgebraicGeometry.Scheme.isLocalSite_smallEtaleTopology`) and the small Nisnevich site of a
henselian local ring (`CommRingCat.isLocalSite_smallNisnevichTopology`).
-/

public section

open CategoryTheory.Limits

universe w' w u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [LocallySmall.{w} C] [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- All positive-degree cohomology of an abelian sheaf on a `w`-locally small local site vanishes,
provided abelian sheaves admit sheafification and their category has `Ext` groups. -/
instance subsingleton_H_succ_of_isLocalSite (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Subsingleton (H F (n + 1)) :=
  have := GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{w} J AddCommGrpCat.{w}
  have : Projective ((constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj J _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F n

end CategoryTheory.Sheaf
