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

On a local site the global sections functor is a left adjoint, so it preserves epimorphisms.
Its left adjoint, the constant sheaf functor, therefore sends the projective group `ℤ` to a
projective sheaf. Sheaf cohomology is `Ext` out of that constant sheaf, so it vanishes in
positive degrees.
-/

public section

open CategoryTheory.Limits

universe w u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- All positive-degree cohomology of an abelian sheaf on a local site vanishes. -/
instance subsingleton_H_succ_of_isLocalSite (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    Subsingleton (H F (n + 1)) :=
  have : Projective ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj J _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F n

end CategoryTheory.Sheaf
