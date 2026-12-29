/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.Algebra.Category.Grp.KummerSequence
import Mathlib.Algebra.Category.Grp.Limits

/-!
# The sheaf of homomorphisms from the rational numbers

For a sheaf `F` of abelian groups, the presheaf `U ↦ (ℚ →+ F(U))` of compatible systems of roots of
sections of `F` is a sheaf (`CategoryTheory.Presheaf.IsSheaf.homRatFunctor`).
-/

public section

universe w v u

namespace CategoryTheory.Presheaf

/-- If `F` is a sheaf of abelian groups, then so is `U ↦ (ℚ →+ F(U))`. -/
theorem IsSheaf.homRatFunctor {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (hF : Presheaf.IsSheaf J F) :
    Presheaf.IsSheaf J F.homRatFunctor := by
  -- homomorphisms from every group, here `ℚ`, into a sheaf of abelian groups form a sheaf of types
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{w}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_iso _ F.homRatFunctorCompForgetIso.symm (hF _)

end CategoryTheory.Presheaf
