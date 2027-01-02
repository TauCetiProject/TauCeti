/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The unit section of a monoid object of a slice category

Let `G` be a monoid object of `Over S`, for the cartesian monoidal structure given by pullbacks, for
instance a monoid scheme over `S`. Its unit is a section `η[G].left : S ⟶ G` of the structure
morphism, which is therefore a split epimorphism
(`CategoryTheory.Over.isSplitEpi_hom_of_monObj`).
-/

public section

open CategoryTheory Limits MonObj

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C}

/-- The structure morphism of a monoid object of `Over S` is a split epimorphism, by the unit
section. -/
theorem isSplitEpi_hom_of_monObj (G : Over S) [MonObj G] : IsSplitEpi G.hom :=
  .mk' ⟨η[G].left, (Over.w η[G]).trans Over.tensorUnit_hom⟩

end CategoryTheory.Over
