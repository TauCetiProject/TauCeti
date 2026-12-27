/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The sheaf of sets underlying a sheaf of abelian groups

A sheaf of abelian groups on a site `C` has an underlying sheaf of sets
(`CategoryTheory.Sheaf.sectionSheaf`). Its sections are lifted to a universe containing the
morphisms of `C`, so that they can be compared with constructions indexed by covering families.
-/

public section

universe w v u

namespace CategoryTheory.Sheaf

/-- The sheaf of sets underlying a sheaf of abelian groups, with sections lifted to the universe
`max w v`, where `v` is the universe of the morphisms of the site `C`. -/
abbrev sectionSheaf {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (G : Sheaf J AddCommGrpCat.{w}) : Sheaf J (Type (max w v)) :=
  (sheafCompose J uliftFunctor.{v, w}).obj ((sheafCompose J (forget AddCommGrpCat.{w})).obj G)

end CategoryTheory.Sheaf
