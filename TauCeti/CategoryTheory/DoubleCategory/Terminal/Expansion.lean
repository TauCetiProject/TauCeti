/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.NonIdSubquiver
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Restrict
public import TauCeti.CategoryTheory.DoubleCategory.Terminal.Basic

/-!
# The terminal expansion and its nonidentity restriction

The expansion of `StrictDoubleCategory.terminal` has a unique cell on every path boundary.
Restricting its generating arrows to nonidentity arrows gives an implicit double category
with no generators, while preserving uniqueness of cells.
-/

public section

universe u

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

namespace terminal

/-- Every path boundary in the terminal expansion carries a unique cell. -/
noncomputable instance expandUniqueCell {a b c d : Discrete PUnit.{u + 1}}
    (p : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a b)
    (q : Edge (pathCategory (Discrete PUnit.{u + 1}) _) c d)
    (l : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a c)
    (r : Edge (pathCategory (Discrete PUnit.{u + 1}) _) b d) :
    Unique (terminal.{u}.expand.Cell p q l r) :=
  (Equiv.cast (terminal.{u}.toDoubleCategoryStruct.expand_Cell p q l r)).unique

/-- The expansion of the terminal strict double category restricted to nonidentity generating
arrows in both directions. -/
abbrev expandRestrictNonId :
    ImplicitDoubleCategory.{0} (Discrete PUnit.{u + 1})
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1}))))
      (Quiver.wideSubquiver _
        (Category.nonIdSubquiver (inferInstance : Category.{u} (Discrete PUnit.{u + 1})))) :=
  terminal.{u}.expandRestrict (Category.nonIdSubquiver _) (Category.nonIdSubquiver _)

/-- Every boundary in the nonidentity-restricted terminal expansion carries a unique cell. -/
noncomputable instance expandRestrictNonId_uniqueCell
    {a b c d : Discrete PUnit.{u + 1}}
    (p : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a b)
    (q : Edge (pathCategory (Discrete PUnit.{u + 1}) _) c d)
    (l : Edge (pathCategory (Discrete PUnit.{u + 1}) _) a c)
    (r : Edge (pathCategory (Discrete PUnit.{u + 1}) _) b d) :
    Unique (expandRestrictNonId.{u}.Cell p q l r) :=
  inferInstance

end terminal

end TauCeti.StrictDoubleCategory
