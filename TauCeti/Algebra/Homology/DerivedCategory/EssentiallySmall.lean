/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.EssentiallySmall
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# Essential smallness of the derived category

The derived category of an essentially `w`-small abelian category `C` is essentially `w`-small,
since it is a localization of the homotopy category of complexes in `C`, which is essentially
`w`-small. The universe of the morphisms chosen for `DerivedCategory C` plays no role.

The same then holds for every full subcategory, by
`CategoryTheory.ObjectProperty.essentiallySmall_of_ambient`. In particular the bounded derived
category of `C` is essentially `w`-small, as is needed to form its triangulated Grothendieck group.

## Main results

* `DerivedCategory.essentiallySmall`: the derived category of an essentially small abelian category
  is essentially small.
-/

public section

open CategoryTheory

universe w w' v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- **The derived category of an essentially small abelian category is essentially small.** -/
instance essentiallySmall [EssentiallySmall.{w} C] : EssentiallySmall.{w} (DerivedCategory C) :=
  Functor.IsLocalization.essentiallySmall Qh (HomotopyCategory.quasiIso C (.up ℤ))

end DerivedCategory
